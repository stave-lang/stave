#!/usr/bin/env python3
import argparse
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(machine):
    spec = importlib.util.spec_from_file_location("corpus", os.path.join(HERE, "..", machine + "leaf", "corpus.py"))
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    return corpus


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machine", choices=("x64", "a64"))
    ap.add_argument("closeset")
    ap.add_argument("out")
    ap.add_argument("--build", nargs=2, metavar=("STAVE", "SOURCE"))
    ap.add_argument("--all", action="store_true")
    args, rest = ap.parse_known_args()
    corpus = load(args.machine)
    if args.build:
        corpus.build(args.build[0], args.build[1], args.out, False)
    if not args.all and not {"--fn", "--records"} & set(rest):
        rest = ["--records", os.path.join(args.out, "records.tsv")] + rest
    sys.exit(subprocess.run([args.closeset, args.machine] + corpus.prepare(args.out) + rest).returncode)


if __name__ == "__main__":
    main()
