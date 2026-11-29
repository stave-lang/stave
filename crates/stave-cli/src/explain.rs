//! `stave explain EXXXX [--json]` (contracts/cli.md): the registry entry of a diagnostic code,
//! from the table the diagnostics are built from. No package or library is read. Always stage0
//! (`--compiler` is accepted and ignored).

use std::fmt::Write as _;
use std::io::Write;

use stave_diag::{Entry, RenderError, Shape, json_string as quote, outline};

use crate::args::Args;
use crate::{EXIT_OK, EXIT_USAGE, internal_error};

pub(crate) fn run(a: &Args, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    // the argument parser requires the code and checks its form
    let code = a.code.as_deref().unwrap_or_default();
    let Some(entry) = stave_diag::entry(code) else {
        let _ = writeln!(err, "stave: `{code}` is not a registered diagnostic code");
        return EXIT_USAGE;
    };
    let text = if a.json { Ok(json(entry)) } else { human(entry) };
    match text {
        Ok(t) => {
            let _ = out.write_all(t.as_bytes());
            EXIT_OK
        }
        Err(e) => internal_error(&e.to_string(), err),
    }
}

/// The text form of `entry`: severity, area, rule, and holes, then the templates of each shape,
/// the base shape first, each hole written `<name>`.
pub fn human(entry: &'static Entry) -> Result<String, RenderError> {
    let mut s = String::new();
    if entry.retired {
        let _ = writeln!(s, "{}: retired\nrule: {}", entry.code, entry.rule);
        return Ok(s);
    }
    let severity = entry.severity.as_str();
    let _ = writeln!(s, "{}: {severity} ({})\nrule: {}", entry.code, entry.area, entry.rule);
    if !entry.located {
        s.push_str("location: none\n");
    }
    for h in entry.holes {
        let _ = write!(s, "hole <{}>: {}", h.name, h.kind.as_str());
        for (i, choice) in h.choices.iter().enumerate() {
            let sep = if i == 0 { ", one of " } else { ", " };
            let _ = write!(s, "{sep}{}", quote(choice));
        }
        s.push('\n');
    }
    for shape in entry.shapes {
        push_shape(&mut s, entry, shape)?;
    }
    Ok(s)
}

fn push_shape(s: &mut String, entry: &'static Entry, shape: &'static Shape) -> Result<(), RenderError> {
    if shape.case.is_empty() {
        s.push_str("\nbase shape\n");
    } else {
        let _ = writeln!(s, "\ncase {}", shape.case);
    }
    let _ = writeln!(s, "  message: {}", outline(entry, shape.message)?);
    for l in shape.labels {
        let _ = writeln!(s, "  label at {}: {}", l.at, outline(entry, l.text)?);
    }
    if let Some(f) = &shape.fix {
        let description = outline(entry, f.description)?;
        let _ = writeln!(s, "  fix ({}): {description}", f.applicability.as_str());
        for e in f.edits {
            let _ = writeln!(s, "  edit at {}: {}", e.at, quote(&outline(entry, e.replacement)?));
        }
    }
    if let Some(h) = shape.help {
        let _ = writeln!(s, "  help: {}", outline(entry, h)?);
    }
    Ok(())
}

/// The `--json` form: one object on one line, the templates as the registry writes them
/// (`{name}` a hole, `{{` and `}}` literal braces).
pub fn json(entry: &'static Entry) -> String {
    let mut s = format!(
        "{{\"code\":{},\"retired\":{},\"rule\":{}",
        quote(entry.code),
        entry.retired,
        quote(entry.rule)
    );
    if !entry.retired {
        let holes = entry.holes.iter().map(|h| {
            format!(
                "{{\"name\":{},\"kind\":{},\"choices\":[{}]}}",
                quote(h.name),
                quote(h.kind.as_str()),
                list(h.choices.iter().map(|c| quote(c)))
            )
        });
        let _ = write!(
            s,
            ",\"severity\":{},\"area\":{},\"located\":{},\"holes\":[{}],\"shapes\":[{}]",
            quote(entry.severity.as_str()),
            quote(entry.area),
            entry.located,
            list(holes),
            list(entry.shapes.iter().map(json_shape))
        );
    }
    s.push_str("}\n");
    s
}

fn json_shape(shape: &Shape) -> String {
    let labels =
        shape.labels.iter().map(|l| format!("{{\"at\":{},\"text\":{}}}", quote(l.at), quote(l.text)));
    let mut s = format!(
        "{{\"case\":{},\"message\":{},\"labels\":[{}]",
        quote(shape.case),
        quote(shape.message),
        list(labels)
    );
    if let Some(f) = &shape.fix {
        let edits = f
            .edits
            .iter()
            .map(|e| format!("{{\"at\":{},\"replacement\":{}}}", quote(e.at), quote(e.replacement)));
        let _ = write!(
            s,
            ",\"fix\":{{\"description\":{},\"applicability\":{},\"edits\":[{}]}}",
            quote(f.description),
            quote(f.applicability.as_str()),
            list(edits)
        );
    }
    if let Some(h) = shape.help {
        let _ = write!(s, ",\"help\":{}", quote(h));
    }
    s.push('}');
    s
}

/// The items of a JSON array, without its brackets.
fn list(items: impl Iterator<Item = String>) -> String {
    items.collect::<Vec<_>>().join(",")
}
