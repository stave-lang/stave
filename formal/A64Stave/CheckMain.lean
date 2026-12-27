import A64Stave.Corpus

def main (a : List String) : IO UInt32 := do
  match a with
  | pre :: ir :: reqs =>
    let ls ← reqs.mapM fun (r : String) => return (← IO.FS.lines (System.FilePath.mk r)).toList
    A64Stave.Corpus.checkAll pre ir (A64Stave.Corpus.liftAll ls.flatten)
  | _ => IO.eprintln "usage: a64check PREFIX IRTEXT REQUEST.."; return 2
