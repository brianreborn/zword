use anyhow::{Context, Result, bail, ensure};
use clap::{Parser, ValueEnum};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

#[path = "zword_bench/qualification.rs"]
mod qualification;
use qualification::{Assessment, Oracle};

const GNU_TIME: &str = "/usr/bin/time";
const MAX_JSON_ANSWER_BYTES: usize = 2 * 1024 * 1024;
const MAX_ASSERTIONS: usize = 64;

#[derive(Parser)]
#[command(about = "Measure reproducible command-line comparison trials on Linux")]
struct Args {
    /// JSON description of the workload and commands
    case: PathBuf,
    #[arg(long, value_enum)]
    cache: Cache,
    #[arg(long, default_value = "5", value_parser = clap::value_parser!(u32).range(1..))]
    trials: u32,
}

#[derive(Clone, Copy, Deserialize, Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
enum Cache {
    Cold,
    Warm,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: String,
    workload: String,
    host_conditions: String,
    input: Input,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    oracle: Option<Input>,
    commands: Vec<ToolCommand>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    path: PathBuf,
    sha256: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ToolCommand {
    name: String,
    version: String,
    workers: u32,
    settings: String,
    argv: Vec<String>,
    #[serde(default)]
    cwd: Option<PathBuf>,
    #[serde(default)]
    env: BTreeMap<String, String>,
    /// Expected JSON values at RFC 6901 pointers in stdout.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    expect: BTreeMap<String, serde_json::Value>,
}

#[derive(Serialize)]
struct OutputDigest {
    bytes: u64,
    sha256: String,
}

#[derive(Serialize)]
struct Metrics {
    wall_seconds: f64,
    user_cpu_seconds: f64,
    system_cpu_seconds: f64,
    total_cpu_seconds: f64,
    peak_rss_kib: u64,
    command_exit_code: Option<i32>,
    command_signal: Option<i32>,
}

#[derive(Serialize)]
struct Trial<'a> {
    command: &'a str,
    round: u32,
    warmup: bool,
    wrapper_exit_code: Option<i32>,
    wrapper_signal: Option<i32>,
    stdout: Option<OutputDigest>,
    metrics: Option<Metrics>,
    answer_verified: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    qualification: Option<Assessment>,
    errors: Vec<String>,
}

#[derive(Serialize)]
struct Report<'a> {
    schema_version: u32,
    platform: &'static str,
    architecture: &'static str,
    gnu_time_version: &'a str,
    cache: Cache,
    rounds: u32,
    case: &'a Case,
    input_sha256_after: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    oracle_sha256_after: Option<String>,
    errors: Vec<String>,
    trials: Vec<Trial<'a>>,
}

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Self> {
        let nonce = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let path = std::env::current_dir()?
            .join(std::env::temp_dir())
            .join(format!("zword-bench-{}-{nonce}", std::process::id()));
        let mut directory = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            directory.mode(0o700);
        }
        directory.create(&path)?;
        Ok(Self(path))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_file(self.0.join("time"));
        let _ = fs::remove_dir(&self.0);
    }
}

fn digest(reader: impl Read) -> io::Result<OutputDigest> {
    digest_and_capture(reader, None)
}

fn digest_and_capture(
    mut reader: impl Read,
    mut capture: Option<&mut Vec<u8>>,
) -> io::Result<OutputDigest> {
    let mut buffer = [0; 64 * 1024];
    let mut hasher = Sha256::new();
    let mut bytes = 0_u64;
    loop {
        let count = reader.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        bytes += count as u64;
        hasher.update(&buffer[..count]);
        if let Some(capture) = capture.as_mut() {
            let remaining = (MAX_JSON_ANSWER_BYTES + 1).saturating_sub(capture.len());
            capture.extend_from_slice(&buffer[..count.min(remaining)]);
        }
    }
    Ok(OutputDigest {
        bytes,
        sha256: format!("{:x}", hasher.finalize()),
    })
}

fn parse_metrics(report: &str) -> Result<Metrics> {
    let mut lines = report.lines();
    let values = lines.next_back().context("GNU time output was empty")?;
    let fields: Vec<_> = values.split_whitespace().collect();
    ensure!(fields.len() == 5, "expected five GNU time fields");
    let wall_seconds: f64 = fields[0].parse()?;
    let user_cpu_seconds: f64 = fields[1].parse()?;
    let system_cpu_seconds: f64 = fields[2].parse()?;
    let total_cpu_seconds = user_cpu_seconds + system_cpu_seconds;
    for seconds in [
        wall_seconds,
        user_cpu_seconds,
        system_cpu_seconds,
        total_cpu_seconds,
    ] {
        ensure!(seconds.is_finite() && seconds >= 0.0, "invalid time value");
    }
    let mut command_exit_code = Some(fields[4].parse()?);
    let mut command_signal = None;
    if let Some(status_line) = lines.next() {
        if let Some(number) = status_line.strip_prefix("Command terminated by signal ") {
            command_exit_code = None;
            command_signal = Some(number.parse()?);
        } else if let Some(number) =
            status_line.strip_prefix("Command exited with non-zero status ")
        {
            ensure!(
                command_exit_code == Some(number.parse()?),
                "inconsistent GNU time exit code"
            );
        } else {
            bail!("unexpected GNU time status line: {status_line}");
        }
        ensure!(lines.next().is_none(), "expected one GNU time status line");
    }
    Ok(Metrics {
        wall_seconds,
        user_cpu_seconds,
        system_cpu_seconds,
        total_cpu_seconds,
        peak_rss_kib: fields[3].parse()?,
        command_exit_code,
        command_signal,
    })
}

fn signal(status: &ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

fn measure<'a>(
    command: &'a ToolCommand,
    round: u32,
    warmup: bool,
    scratch: &Scratch,
    oracle: Option<&Oracle>,
) -> Trial<'a> {
    let mut trial = Trial {
        command: &command.name,
        round,
        warmup,
        wrapper_exit_code: None,
        wrapper_signal: None,
        stdout: None,
        metrics: None,
        answer_verified: (!command.expect.is_empty()).then_some(false),
        qualification: None,
        errors: Vec::new(),
    };
    if let Err(error) = run_command(command, &scratch.0.join("time"), &mut trial, oracle) {
        trial.errors.push(format!("{error:#}"));
    }
    if let Some(oracle) = oracle
        && trial.qualification.is_none()
    {
        trial.qualification = Some(oracle.evaluate(None, false));
    }
    trial
}

fn run_command(
    command: &ToolCommand,
    time_path: &Path,
    trial: &mut Trial<'_>,
    oracle: Option<&Oracle>,
) -> Result<()> {
    File::create(time_path).context("resetting GNU time output")?;
    let mut process = Command::new(GNU_TIME);
    process
        .args(["--format=%e %U %S %M %x", "--output"])
        .arg(time_path)
        .arg("--")
        .args(&command.argv)
        .envs(&command.env)
        .env("LC_ALL", "C")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    if let Some(cwd) = &command.cwd {
        process.current_dir(cwd);
    }
    let mut child = process.spawn().context("launching GNU time")?;
    let mut answer = Vec::new();
    let output = digest_and_capture(
        child.stdout.take().expect("stdout was piped"),
        (trial.answer_verified.is_some() || oracle.is_some()).then_some(&mut answer),
    );
    let status = child.wait().context("waiting for GNU time")?;
    trial.wrapper_exit_code = status.code();
    trial.wrapper_signal = signal(&status);
    if !status.success() {
        trial.errors.push(format!("GNU time returned {status}"));
    }
    match output {
        Ok(output) => trial.stdout = Some(output),
        Err(error) => trial
            .errors
            .push(format!("reading command stdout: {error}")),
    }
    match fs::read_to_string(time_path)
        .context("reading GNU time output")
        .and_then(|report| parse_metrics(&report).context("parsing GNU time output"))
    {
        Ok(metrics) => trial.metrics = Some(metrics),
        Err(error) => trial.errors.push(format!("{error:#}")),
    }
    if let Some(oracle) = oracle {
        let execution_ok = status.success()
            && trial.stdout.is_some()
            && trial
                .metrics
                .as_ref()
                .is_some_and(|metrics| metrics.command_exit_code == Some(0));
        let observation = if trial.stdout.is_some() {
            match parse_answer(&answer) {
                Ok(answer) => Some(answer),
                Err(error) => {
                    trial.errors.push(format!("{error:#}"));
                    None
                }
            }
        } else {
            None
        };
        trial.qualification = Some(oracle.evaluate(observation, execution_ok));
    }
    if trial.answer_verified.is_some() && status.success() && trial.stdout.is_some() {
        let answer = parse_answer(&answer)?;
        for (pointer, expected) in &command.expect {
            match answer.pointer(pointer) {
                Some(observed) if observed == expected => {}
                Some(_) => trial
                    .errors
                    .push(format!("wrong answer at JSON pointer {pointer:?}")),
                None => trial
                    .errors
                    .push(format!("missing answer at JSON pointer {pointer:?}")),
            }
        }
        trial.answer_verified = Some(trial.errors.is_empty());
    }
    Ok(())
}

fn parse_answer(answer: &[u8]) -> Result<serde_json::Value> {
    ensure!(
        answer.len() <= MAX_JSON_ANSWER_BYTES,
        "JSON answer exceeds {MAX_JSON_ANSWER_BYTES} bytes"
    );
    serde_json::from_slice(answer).context("parsing benchmark JSON answer")
}

fn input_digest(input: &Input) -> Result<String> {
    let file =
        File::open(&input.path).with_context(|| format!("opening {}", input.path.display()))?;
    Ok(digest(file)?.sha256)
}

fn valid_sha256(value: &str) -> bool {
    value.len() == 64 && value.bytes().all(|byte| byte.is_ascii_hexdigit())
}

fn load_oracle(input: &Input) -> Result<Oracle> {
    ensure!(
        valid_sha256(&input.sha256),
        "expected a 64-digit hexadecimal oracle SHA-256"
    );
    let file = File::open(&input.path)
        .with_context(|| format!("opening oracle {}", input.path.display()))?;
    let mut bytes = Vec::new();
    file.take(MAX_JSON_ANSWER_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() <= MAX_JSON_ANSWER_BYTES,
        "oracle exceeds {MAX_JSON_ANSWER_BYTES} bytes"
    );
    let actual = format!("{:x}", Sha256::digest(&bytes));
    ensure!(
        actual.eq_ignore_ascii_case(&input.sha256),
        "oracle SHA-256 differs from case declaration"
    );
    let oracle: Oracle = serde_json::from_slice(&bytes).context("parsing independent oracle")?;
    oracle.validate(MAX_ASSERTIONS)?;
    Ok(oracle)
}

fn validate(case: &Case) -> Result<()> {
    ensure!(!case.name.trim().is_empty(), "case name is required");
    ensure!(!case.workload.trim().is_empty(), "workload is required");
    ensure!(
        !case.host_conditions.trim().is_empty(),
        "host conditions are required"
    );
    ensure!(
        !case.commands.is_empty(),
        "at least one command is required"
    );
    let mut names = std::collections::BTreeSet::new();
    for command in &case.commands {
        ensure!(!command.name.trim().is_empty(), "command name is required");
        ensure!(
            names.insert(&command.name),
            "duplicate command name {}",
            command.name
        );
        ensure!(
            !command.version.trim().is_empty()
                && command.workers > 0
                && !command.settings.trim().is_empty(),
            "{} requires a version, positive worker count, and settings",
            command.name
        );
        ensure!(
            command
                .argv
                .first()
                .is_some_and(|program| !program.trim().is_empty()),
            "{} requires a nonempty argv executable",
            command.name
        );
        ensure!(
            command.env.get("LC_ALL").is_none_or(|locale| locale == "C"),
            "{} must use the C locale for GNU time",
            command.name
        );
        ensure!(
            command.expect.len() <= MAX_ASSERTIONS
                && command.expect.keys().all(|pointer| valid_pointer(pointer)),
            "{} requires at most {MAX_ASSERTIONS} valid JSON assertion pointers",
            command.name
        );
        ensure!(
            case.oracle.is_none() || command.expect.is_empty(),
            "{} cannot combine command-specific expectations with a shared oracle",
            command.name
        );
    }
    ensure!(
        valid_sha256(&case.input.sha256),
        "expected a 64-digit hexadecimal input SHA-256"
    );
    ensure!(
        input_digest(&case.input)?.eq_ignore_ascii_case(&case.input.sha256),
        "input SHA-256 differs from case declaration"
    );
    Ok(())
}

fn valid_pointer(pointer: &str) -> bool {
    if pointer.is_empty() {
        return true;
    }
    if !pointer.starts_with('/') || pointer.len() > 1024 {
        return false;
    }
    let mut bytes = pointer.bytes();
    while let Some(byte) = bytes.next() {
        if byte == b'~' && !matches!(bytes.next(), Some(b'0' | b'1')) {
            return false;
        }
    }
    true
}

fn run(args: Args) -> Result<bool> {
    ensure!(
        cfg!(unix),
        "this harness requires Unix or WSL"
    );
    let file =
        File::open(&args.case).with_context(|| format!("opening {}", args.case.display()))?;
    let case: Case = serde_json::from_reader(file).context("parsing case JSON")?;
    validate(&case)?;
    let oracle = case.oracle.as_ref().map(load_oracle).transpose()?;
    let version = Command::new(GNU_TIME)
        .arg("--version")
        .env("LC_ALL", "C")
        .output()?;
    let version = String::from_utf8_lossy(&version.stdout);
    let version = version.lines().next().unwrap_or_default();
    ensure!(
        version.contains("GNU Time"),
        "expected GNU time at {GNU_TIME}"
    );

    let scratch = Scratch::new()?;
    let mut report = Report {
        schema_version: if oracle.is_some() { 3 } else { 2 },
        platform: std::env::consts::OS,
        architecture: std::env::consts::ARCH,
        gnu_time_version: version,
        cache: args.cache,
        rounds: args.trials,
        case: &case,
        input_sha256_after: None,
        oracle_sha256_after: None,
        errors: Vec::new(),
        trials: Vec::new(),
    };
    if matches!(args.cache, Cache::Warm) {
        for command in &case.commands {
            report
                .trials
                .push(measure(command, 0, true, &scratch, oracle.as_ref()));
        }
    }
    for round in 1..=args.trials {
        let start = (round as usize - 1) % case.commands.len();
        for command in case.commands[start..].iter().chain(&case.commands[..start]) {
            report
                .trials
                .push(measure(command, round, false, &scratch, oracle.as_ref()));
        }
    }
    if let Some(oracle) = &case.oracle {
        match input_digest(oracle) {
            Ok(sha256) => {
                if !sha256.eq_ignore_ascii_case(&oracle.sha256) {
                    report
                        .errors
                        .push("oracle SHA-256 changed during the run".into());
                }
                report.oracle_sha256_after = Some(sha256);
            }
            Err(error) => report
                .errors
                .push(format!("verifying oracle after the run: {error:#}")),
        }
    }
    match input_digest(&case.input) {
        Ok(sha256) => {
            if !sha256.eq_ignore_ascii_case(&case.input.sha256) {
                report
                    .errors
                    .push("input SHA-256 changed during the run".into());
            }
            report.input_sha256_after = Some(sha256);
        }
        Err(error) => report
            .errors
            .push(format!("verifying input after the run: {error:#}")),
    }
    if !report.errors.is_empty() {
        for trial in &mut report.trials {
            if let Some(assessment) = &mut trial.qualification {
                assessment.qualifies = false;
            }
        }
    }
    let mut output = io::stdout().lock();
    serde_json::to_writer_pretty(&mut output, &report)?;
    writeln!(output)?;
    Ok(report.errors.is_empty() && report.trials.iter().all(|trial| trial.errors.is_empty()))
}

#[path = "zword_mcp/panic_hook.rs"]
mod panic_hook;

fn main() -> Result<()> {
    panic_hook::install();
    if !run(Args::parse())? {
        bail!("benchmark reported one or more errors");
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn measures_stdout_and_nonzero_command_status() {
        let scratch = Scratch::new().unwrap();
        let mut command = ToolCommand {
            name: "fixture".into(),
            version: "test".into(),
            workers: 1,
            settings: "test".into(),
            argv: vec!["/usr/bin/printf".into(), "%s".into(), "abc".into()],
            cwd: None,
            env: BTreeMap::new(),
            expect: BTreeMap::new(),
        };
        let trial = measure(&command, 1, false, &scratch, None);
        assert!(trial.errors.is_empty(), "{:?}", trial.errors);
        let stdout = trial.stdout.unwrap();
        assert_eq!(stdout.bytes, 3);
        assert_eq!(
            stdout.sha256,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(trial.metrics.unwrap().command_exit_code, Some(0));

        command.argv = vec!["/usr/bin/false".into()];
        let trial = measure(&command, 2, false, &scratch, None);
        assert_eq!(trial.wrapper_exit_code, Some(1));
        assert_eq!(trial.metrics.unwrap().command_exit_code, Some(1));
        assert_eq!(trial.stdout.unwrap().bytes, 0);
        assert_eq!(trial.errors.len(), 1);

        command.argv = vec!["/bin/sh".into(), "-c".into(), "kill -TERM $$".into()];
        let trial = measure(&command, 3, false, &scratch, None);
        assert_eq!(trial.wrapper_exit_code, Some(143));
        let metrics = trial.metrics.unwrap();
        assert_eq!(metrics.command_exit_code, None);
        assert_eq!(metrics.command_signal, Some(15));
    }

    #[test]
    fn successful_process_can_fail_the_answer_gate() {
        let scratch = Scratch::new().unwrap();
        let mut command = ToolCommand {
            name: "fixture".into(),
            version: "test".into(),
            workers: 1,
            settings: "test".into(),
            argv: [
                "/usr/bin/printf",
                "%s",
                r#"{"graph":{"instructions":3,"entry":null}}"#,
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
            cwd: None,
            env: BTreeMap::new(),
            expect: [
                ("/graph/instructions".to_owned(), 3.into()),
                ("/graph/entry".to_owned(), serde_json::Value::Null),
            ]
            .into(),
        };
        let passed = measure(&command, 1, false, &scratch, None);
        assert_eq!(passed.answer_verified, Some(true));
        assert!(passed.errors.is_empty());

        command
            .expect
            .insert("/graph/instructions".to_owned(), 4.into());
        command
            .expect
            .insert("/graph/missing".to_owned(), serde_json::Value::Null);
        let failed = measure(&command, 2, false, &scratch, None);
        assert_eq!(failed.answer_verified, Some(false));
        assert_eq!(failed.wrapper_exit_code, Some(0));
        assert_eq!(failed.errors.len(), 2);
        assert!(failed.metrics.is_some());
    }

    #[test]
    fn shared_oracle_keeps_successful_and_nonqualifying_trials() {
        let scratch = Scratch::new().unwrap();
        let oracle: Oracle = serde_json::from_value(serde_json::json!({
            "function_discovery": {"/entries": [32]},
            "semantic_correctness": {"/checks": 7},
            "source_evidence": {"/bytes": "08bf"},
            "coverage": {"/status": "complete"}
        }))
        .unwrap();
        let mut command = ToolCommand {
            name: "first".into(),
            version: "test".into(),
            workers: 1,
            settings: "test".into(),
            argv: vec![
                "/usr/bin/printf".into(),
                "%s".into(),
                r#"{"entries":[32],"checks":7,"bytes":"08bf","status":"complete"}"#.into(),
            ],
            cwd: None,
            env: BTreeMap::new(),
            expect: BTreeMap::new(),
        };
        let passed = measure(&command, 1, false, &scratch, Some(&oracle));
        assert!(passed.qualification.unwrap().qualifies);
        assert!(passed.errors.is_empty());

        command.name = "second".into();
        command.argv[2] = r#"{"entries":[32],"checks":7,"bytes":"08bf","status":"partial"}"#.into();
        let partial = measure(&command, 1, false, &scratch, Some(&oracle));
        assert!(partial.errors.is_empty());
        let assessment = serde_json::to_value(partial.qualification.unwrap()).unwrap();
        assert_eq!(assessment["qualifies"], false);
        assert_eq!(assessment["observation"]["status"], "partial");
        assert_eq!(assessment["function_discovery"]["status"], "passed");
        assert_eq!(assessment["coverage"]["status"], "failed");
    }
}
