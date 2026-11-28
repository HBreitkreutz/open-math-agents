"""Recover LRAT hints from compact DRAT proofs, then check each inference independently."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import lzma
import shutil
import subprocess

from finite_progressions import generate
from verify import check_constructions, replay_hints

HERE = Path(__file__).resolve().parent
DIFFERENCES = {
    31: (1,2,3,4,31),
    37: (1,2,3,4,5,37),
    43: (1,2,3,4,5,43),
    47: (1,2,3,4,5,7,47),
    53: (1,2,3,4,5,53),
    61: (1,2,3,4,5,7,61),
}


def verify(p, checker, differences=None, proof_file=None):
    k, n = p+2, p*(p+1)+3
    check_constructions(p)
    var_count, formula = generate(k, n, p+1, DIFFERENCES[p] if differences is None else differences)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        cnf, proof, hints = work/"problem.cnf", work/"proof.drat", work/"proof.lrat"
        with cnf.open("w", newline="\n", encoding="ascii") as stream:
            print("p cnf", var_count, len(formula), file=stream)
            for clause in formula:
                print(*clause, 0, file=stream)
        with lzma.open(proof_file or HERE/f"p{p}.drat.xz","rb") as src, proof.open("wb") as dst:
            shutil.copyfileobj(src,dst)
        checked = subprocess.run([checker,str(cnf),str(proof),"-i","-U","-L",str(hints)],
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if "s VERIFIED" not in checked.stdout.splitlines():
            raise ValueError(checked.stdout)
        with hints.open(encoding="ascii") as stream:
            count, steps = replay_hints(var_count, formula, stream)
        print(f"p={p}: w2({k};{k})={n}, r_{k}({n-2}..{n})={p*p+1}; "
              f"{count} derived clauses, {steps} verified propagation hints.",flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", required=True, help="Path to the drat-trim executable.")
    parser.add_argument("primes", nargs="*", type=int)
    args = parser.parse_args()
    for prime in args.primes or DIFFERENCES:
        verify(prime, args.checker)
