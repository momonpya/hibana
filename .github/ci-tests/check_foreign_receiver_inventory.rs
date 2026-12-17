//! Exact public inventory for the independent all-raw restoration chain.
mod lean_audit;

use lean_audit::{
    AuditResult, Names, erase_non_code, lean_files, read, require, theorem_declarations,
};
use std::{collections::BTreeSet, path::Path, process::ExitCode};

fn qualified_claims(source: &str) -> AuditResult<Names> {
    let code = erase_non_code(source)?;
    let mut declarations = theorem_declarations(&code)?.into_iter().peekable();
    let mut scopes = Vec::<(&str, bool)>::new();
    let mut names = Names::new();
    let mut end_of_line = 0;
    for line in code.split_inclusive('\n') {
        end_of_line += line.len();
        let mut words = line.split_whitespace();
        match words.next() {
            Some("namespace") => {
                scopes.push((words.next().ok_or("namespace without a name")?, true))
            }
            Some("section") => scopes.push((words.next().unwrap_or(""), false)),
            Some("end") => {
                let (open, _) = scopes.pop().ok_or("unmatched end")?;
                if let Some(close) = words.next() {
                    require(open == close, format!("end {close} does not match {open}"))?;
                }
            }
            _ => {}
        }
        while declarations
            .peek()
            .is_some_and(|(offset, _)| *offset < end_of_line)
        {
            let (_, local) = declarations.next().ok_or("missing declaration")?;
            let name = scopes
                .iter()
                .filter(|(_, namespace)| *namespace)
                .map(|(name, _)| *name)
                .chain([local.as_str()])
                .collect::<Vec<_>>()
                .join(".");
            require(
                name.starts_with("Hibana."),
                format!("claim outside Hibana: {name}"),
            )?;
            require(
                names.insert(name.clone()),
                format!("duplicate claim: {name}"),
            )?;
        }
    }
    require(scopes.is_empty(), "unclosed namespace or section")?;
    Ok(names)
}

fn check(root: &Path) -> AuditResult<()> {
    let listed = read(&root.join("modules.txt"))?;
    let modules = listed.lines().collect::<Vec<_>>();
    let unique = modules.iter().copied().collect::<BTreeSet<_>>();
    require(
        modules.len() == 16 && unique.len() == 16,
        "expected sixteen distinct modules",
    )?;
    require(
        modules.last() == Some(&"RestorationTransportCuts"),
        "final cut is not last",
    )?;
    let actual = lean_files(root)?
        .iter()
        .map(|path| {
            path.file_stem()
                .and_then(|part| part.to_str())
                .map(str::to_owned)
                .ok_or("invalid module name".into())
        })
        .collect::<AuditResult<BTreeSet<String>>>()?;
    let expected = unique
        .iter()
        .map(|name| (*name).to_owned())
        .collect::<BTreeSet<_>>();
    require(
        actual == expected,
        "source module inventory differs from modules.txt",
    )?;
    let mut available = BTreeSet::new();
    let mut claims = Names::new();
    for module in modules {
        require(
            module
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_'),
            "invalid module name",
        )?;
        let source = read(&root.join(format!("{module}.lean")))?;
        for line in erase_non_code(&source)?.lines() {
            let mut words = line.split_whitespace();
            if words.next() != Some("import") {
                continue;
            }
            for imported in words {
                if !imported.starts_with("Hibana.") && !imported.starts_with("Init.") {
                    require(
                        available.contains(imported),
                        format!("unbuilt chain import {imported} in {module}"),
                    )?;
                }
            }
        }
        let local = qualified_claims(&source)?;
        if module == "RestorationTransportCuts" {
            require(
                local.len() == 17,
                "expected seventeen final transport/custody claims",
            )?;
        }
        for name in local {
            require(
                claims.insert(name.clone()),
                format!("duplicate chain claim {name}"),
            )?;
        }
        available.insert(module);
    }
    require(
        claims.len() == 132,
        "expected132 public claims in the complete chain",
    )?;
    let snapshot = read(&root.join("claims.txt"))?;
    let expected = snapshot.lines().map(str::to_owned).collect::<Names>();
    require(
        expected.len() == snapshot.lines().count(),
        "duplicate inventory line",
    )?;
    require(claims == expected, "public claim inventory changed")?;
    println!("FOREIGN_RECEIVER_INVENTORY modules=16 claims=132 final_claims=17");
    Ok(())
}

fn main() -> ExitCode {
    let args = std::env::args_os().collect::<Vec<_>>();
    let result = match args.as_slice() {
        [_, root] => check(Path::new(root)),
        _ => Err("usage: check-foreign-receiver-inventory BUNDLE".into()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("foreign receiver inventory failed: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn namespaces_sections_comments_and_private_helpers_do_not_change_public_inventory() {
        let source = "namespace Hibana.Cut\nsection body\n/- theorem omitted : False -/\nprivate theorem helper : True := by trivial\ntheorem\n  checked : True := helper\nend body\nend Hibana.Cut\n";
        assert_eq!(
            qualified_claims(source).unwrap(),
            Names::from(["Hibana.Cut.checked".into()])
        );
    }

    #[test]
    fn duplicate_names_and_unclosed_scopes_decline() {
        assert!(qualified_claims("namespace Hibana.Cut\ntheorem one : True := by trivial\ntheorem one : True := by trivial\nend Hibana.Cut\n").is_err());
        assert!(
            qualified_claims("namespace Hibana.Cut\ntheorem one : True := by trivial\n").is_err()
        );
    }
}
