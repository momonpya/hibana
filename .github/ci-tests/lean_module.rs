//! Check actual compiled declarations, including private and unprinted proofs.
use std::{
    collections::BTreeSet,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{SystemTime, UNIX_EPOCH},
};

use super::lean_audit::declaration_guard;

pub fn check(
    lean: &str,
    path: &Path,
    output: Option<&Path>,
    separate_audit: bool,
) -> Result<(), String> {
    if separate_audit {
        return check_compiled(
            lean,
            path,
            output.ok_or("separate audit needs an output module")?,
        );
    }
    let source = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut input = String::from("import Lean.Elab.Command\n");
    input.push_str(&source);
    input.push_str(&declaration_guard("definingModule.isNone", &[]));
    let mut command = Command::new(lean);
    command.args(["-j1", "-DwarningAsError=true", "--stdin"]);
    if let Some(output) = output {
        command.arg("-o").arg(output);
    }
    let mut child = command
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("start Lean: {e}"))?;
    // Always reap the compiler, including an early exit while reading input.
    let written = child
        .stdin
        .take()
        .ok_or("missing Lean stdin")?
        .write_all(input.as_bytes());
    let result = child
        .wait_with_output()
        .map_err(|e| format!("wait for Lean: {e}"))?;
    print!("{}", String::from_utf8_lossy(&result.stdout));
    eprint!("{}", String::from_utf8_lossy(&result.stderr));
    if !result.status.success() {
        return Err(format!(
            "Lean rejected {}: {}",
            path.display(),
            result.status
        ));
    }
    written.map_err(|e| format!("write Lean input: {e}"))
}

fn hash(paths: impl IntoIterator<Item = PathBuf>) -> Result<String, String> {
    let paths: Vec<_> = paths.into_iter().collect();
    if paths.is_empty() {
        return Ok(String::new());
    }
    let output = Command::new("shasum")
        .args(["-a", "256", "--"])
        .args(paths)
        .output()
        .map_err(|error| format!("start module-input hashing: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "module-input hashing failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8(output.stdout).map_err(|error| error.to_string())
}

fn import_hashes(roots: &[PathBuf], output: &Path) -> Result<String, String> {
    let mut pending = roots.to_vec();
    let mut seen = BTreeSet::new();
    let mut files = BTreeSet::new();
    while let Some(path) = pending.pop() {
        let path = path
            .canonicalize()
            .map_err(|error| format!("{}: {error}", path.display()))?;
        if !seen.insert(path.clone()) {
            continue;
        }
        if path.is_dir() {
            for entry in fs::read_dir(&path).map_err(|error| error.to_string())? {
                pending.push(entry.map_err(|error| error.to_string())?.path());
            }
        } else if path != output && path.extension().is_some_and(|ext| ext == "olean") {
            files.insert(path);
        }
    }
    hash(files)
}

// Keep expensive kernel reduction and Lean's declaration-inspection metadata
// in different processes. The second process checks every declaration in the
// exact newly compiled module, including unused/private axioms. The guard and
// permitted axiom set are identical to the ordinary combined check above.
fn check_compiled(lean: &str, path: &Path, output: &Path) -> Result<(), String> {
    let path = path.canonicalize().map_err(|error| error.to_string())?;
    let parent = path.parent().ok_or("source has no parent")?;
    let module = path
        .file_stem()
        .and_then(|name| name.to_str())
        .ok_or("invalid module filename")?;
    if module.is_empty()
        || !module
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || module.as_bytes()[0].is_ascii_digit()
    {
        return Err("separate module audit requires a simple Lean module filename".into());
    }
    let output_parent = output
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .canonicalize()
        .map_err(|error| error.to_string())?;
    if output_parent != parent
        || output.file_stem() != path.file_stem()
        || output.extension().is_none_or(|ext| ext != "olean")
    {
        return Err("source and output must be the same-named module in one directory".into());
    }
    let output = output_parent.join(output.file_name().ok_or("missing output filename")?);
    let source_hash = hash([path.clone()])?;
    let mut roots = vec![parent.to_path_buf()];
    roots.extend(
        env::split_paths(&env::var_os("LEAN_PATH").unwrap_or_default())
            .filter(|path| !path.as_os_str().is_empty()),
    );
    let roots = roots
        .into_iter()
        .map(|path| path.canonicalize().map_err(|error| error.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let imports = import_hashes(&roots, &output)?;
    match fs::remove_file(&output) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(error.to_string()),
    }
    let started = SystemTime::now();
    let compiled = Command::new(lean)
        .args(["-j1", "-DwarningAsError=true", "-o"])
        .arg(&output)
        .arg(&path)
        .current_dir(parent)
        .output()
        .map_err(|error| format!("compile source module: {error}"))?;
    print!("{}", String::from_utf8_lossy(&compiled.stdout));
    eprint!("{}", String::from_utf8_lossy(&compiled.stderr));
    if !compiled.status.success() {
        return Err(format!(
            "Lean rejected {}: {}",
            path.display(),
            compiled.status
        ));
    }
    let modified = fs::metadata(&output)
        .and_then(|metadata| metadata.modified())
        .map_err(|error| format!("new compiled module: {error}"))?;
    if modified < started {
        return Err("compiled module predates this compilation".into());
    }
    let object_hash = hash([output.clone()])?;
    println!("HIBANA_MODULE_SOURCE_SHA256={}", source_hash.trim());
    println!("HIBANA_MODULE_OBJECT_SHA256={}", object_hash.trim());
    println!(
        "HIBANA_MODULE_CREATED_NS={}",
        modified
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos()
    );
    let import_manifest = output.with_extension("imports.sha256");
    fs::write(&import_manifest, &imports).map_err(|error| error.to_string())?;
    println!(
        "HIBANA_MODULE_IMPORT_MANIFEST_SHA256={}",
        hash([import_manifest])?.trim()
    );
    let query = format!(
        "import {module}\nimport Lean.Elab.Command\n{}",
        declaration_guard(&format!("definingModule == some `{module}"), &[])
    );
    let mut auditor = Command::new(lean)
        .args(["-j1", "-DwarningAsError=true", "--stdin"])
        .env(
            "LEAN_PATH",
            env::join_paths(&roots).map_err(|error| error.to_string())?,
        )
        .current_dir(parent)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("start compiled module audit: {error}"))?;
    let written = auditor
        .stdin
        .take()
        .ok_or("missing audit stdin")?
        .write_all(query.as_bytes());
    let audited = auditor
        .wait_with_output()
        .map_err(|error| format!("wait for module audit: {error}"))?;
    print!("{}", String::from_utf8_lossy(&audited.stdout));
    eprint!("{}", String::from_utf8_lossy(&audited.stderr));
    if source_hash != hash([path.clone()])?
        || object_hash != hash([output.clone()])?
        || imports != import_hashes(&roots, &output)?
    {
        return Err("source, new compiled object or imported module changed during audit".into());
    }
    println!(
        "HIBANA_MODULE_IMPORTS_UNCHANGED={}",
        imports.lines().count()
    );
    if !audited.status.success() {
        return Err(format!(
            "compiled module audit rejected {module}: {}",
            audited.status
        ));
    }
    written.map_err(|error| format!("write module audit: {error}"))
}
