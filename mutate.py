# For each mutant of mutants.py, in a copy of the repo: do the proofs of
# Shop/Proofs.lean still check, and which properties does `lake exe check` find
# broken? Prints a table; with --spec FILE.lean, uses another file of proofs.
#   python3 mutate.py [--spec Shop/Proofs.lean] [--only NAME]
import argparse, pathlib, shutil, subprocess, sys, tempfile
from mutants import MUTANTS, NOTHING, REPAIRS

ROOT = pathlib.Path(__file__).resolve().parent
PROPS = ['FreeNeverNegative', 'ReservedIsPlaced', 'StockMovesOnlyByReceiveAndShip',
         'ErrorsChangeNothing', 'FinishedOrdersStay', 'Reference']

def sh(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--spec', default='Shop/Proofs.lean', help='the file of proofs to check against each mutant')
    ap.add_argument('--only')
    ap.add_argument('--tests', help='a file of tests with a main, run with lean --run, instead of proofs')
    ap.add_argument('--no-check', action='store_true', help='only the proofs')
    a = ap.parse_args()
    spec = (ROOT / (a.tests or a.spec)).resolve()
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp) / 'repo'
        shutil.copytree(ROOT, work, ignore=shutil.ignore_patterns('.git', 'results'))
        shutil.copy(spec, work / 'Shop' / 'Under.lean')
        impl = (work / 'Shop' / 'Impl.lean').read_text()
        under = (work / 'Shop' / 'Under.lean').read_text()
        mine = a.spec == 'Shop/Proofs.lean' and not a.tests
        for name, what, patches in [('original', 'the implementation as it is', [])] + MUTANTS + [NOTHING]:
            if a.only and name != a.only:
                continue
            text = impl
            for old, new in patches:
                assert text.count(old) == 1, (name, old)
                text = text.replace(old, new)
            (work / 'Shop' / 'Impl.lean').write_text(text)
            b = sh(['lake', 'build', 'Shop.Spec', 'Shop.Ref'], work)
            if b.returncode != 0:
                print(f'{name}: the mutant does not compile\n{b.stdout[-2000:]}', file=sys.stderr)
                sys.exit(2)
            repaired = False
            proofs = under
            if mine and name in REPAIRS:
                for old, new in REPAIRS[name]:
                    assert proofs.count(old) == 1, (name, old)
                    proofs = proofs.replace(old, new)
                repaired = True
            (work / 'Shop' / 'Under.lean').write_text(proofs)
            if a.tests:
                p = sh(['lake', 'env', 'lean', '--run', 'Shop/Under.lean'], work)
            else:
                p = sh(['lake', 'env', 'lean', 'Shop/Under.lean'], work)
            proved = p.returncode == 0 and 'sorry' not in p.stdout
            broken = []
            if not a.no_check:
                c = sh(['lake', 'exe', 'check', '5'], work)
                broken = [prop for prop in PROPS if f'{prop}: broken' in c.stdout]
            rows.append((name, proved, broken))
            word = ('pass ' if proved else 'fail ') if a.tests else ('check' if proved else 'fail ')
            if repaired:
                word += ' (after a one-line repair)'
            print(f'{name:24} {"tests" if a.tests else "proofs"} {word}  broken: {", ".join(broken) or "-"}', flush=True)
        (work / 'Shop' / 'Impl.lean').write_text(impl)

main()
