"""Clean build, inspection of theorem types, and Lean kernel replay. No downloads."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'formal'
FILES = 'SparseSelection Word Cuts Length Estimate'.split()

TYPES = """import Estimate

open GroupAnd
#print GroupAnd.eval
#print GroupAnd.ComputesAND
#print GroupAnd.Pieces
#print GroupAnd.Valid
#print GroupAnd.Success
#print GroupAnd.bound
#print GroupAnd.budget
#check GroupAnd.choose_free
#check GroupAnd.runs
#check GroupAnd.fracture
#check GroupAnd.refine_one
#check GroupAnd.simultaneous
#check GroupAnd.Pieces.identity
#check GroupAnd.normalize_eval
#check GroupAnd.rigid_of_and
#check GroupAnd.class_bound
#check GroupAnd.frequency
#check GroupAnd.few
#check GroupAnd.finite_bound
#check GroupAnd.all_groups
#check GroupAnd.exp_budget
#check GroupAnd.cutoff
#check GroupAnd.length_at
#check GroupAnd.main
#print axioms GroupAnd.simultaneous
#print axioms GroupAnd.finite_bound
#print axioms GroupAnd.main
"""

def run(lean, ml, build):
    lib = ml / '.lake'
    deps = [build, lib / 'build/lib']
    deps.extend(p / 'build/lib' for p in sorted((lib / 'packages').glob('*/.lake')))
    if not (deps[1] / 'Mathlib/Analysis/SpecialFunctions/Log/Basic.olean').is_file():
        raise SystemExit('First build Mathlib v4.12.0, or obtain its matching cache.')
    if (ml / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.12.0':
        raise SystemExit('Use Mathlib v4.12.0.')
    if sorted(p.stem for p in SRC.glob('*.lean')) != sorted(FILES):
        raise SystemExit('Unexpected or missing local modules.')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, deps)), LEAN_NUM_THREADS='3')

    def call(*args):
        p = subprocess.run([lean, *args], cwd=build, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        s = p.stdout.decode('utf-8', 'replace').replace('\r\n', '\n').rstrip()
        if s:
            print(s, flush=True)
        if p.returncode or 'warning:' in s:
            raise SystemExit('Verification failed.')
        return s

    if 'version 4.12.0,' not in call('--version'):
        raise SystemExit('Use Lean 4.12.0.')
    print('Mathlib lake-manifest.json SHA256', sha256((ml/'lake-manifest.json').read_bytes()).hexdigest())
    for name in FILES:
        p = SRC / (name + '.lean')
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b',
                     p.read_text(encoding='utf-8')):
            raise SystemExit(f'Inspect proof source {name}.')
        shutil.copyfile(p, build / p.name)
        print('Compile', p.name, flush=True)
        call('-s', '65536', '-o', name + '.olean', p.name)
    (build / 'Statements.lean').write_bytes(TYPES.encode('utf-8'))
    call('-s', '65536', 'Statements.lean')
    print('Local theorem declarations including compiler-generated lemmas', flush=True)
    call('-s', '65536', '--run', ROOT / 'Replay.lean', *FILES)

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, required=True, help='Path to Lean 4.12.0 executable')
    parser.add_argument('--mathlib', type=Path, required=True, help='Built Mathlib root, version 4.12.0')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='group-and-') as td:
        run(args.lean.resolve(), args.mathlib.resolve(), Path(td).resolve())
