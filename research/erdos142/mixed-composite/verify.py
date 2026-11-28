"""Independently replay unit-propagation witnesses for mixed van der Waerden thresholds."""
from pathlib import Path
import lzma
import sys

from finite_progressions import check_witness, generate, progressions

HERE = Path(__file__).resolve().parent

def replay(p):
    k, n, budget = p+2, p*(p+1)+3, p+1
    small = [i*p+1 for i in range(1,p+1)] + [n-1]
    if not check_witness(k,n-1,budget,small):
        raise ValueError("Invalid lower-threshold construction")
    if not check_witness(k,n,budget+1,small+[n]):
        raise ValueError("Invalid upper-threshold construction")
    var_count, formula = generate(k,n,budget)
    clause_count = len(formula)
    learned = {}
    last_id = clause_count
    proved_empty = False
    steps = 0
    with lzma.open(HERE/f"p{p}.rup.xz","rt",encoding="ascii") as stream:
        for row in stream:
            nums = list(map(int,row.split()))
            split = nums.index(0)
            index, clause = nums[0], nums[1:split]
            hints=nums[split+1:-1]
            if nums[-1]!=0 or index<=last_id or not hints:
                raise ValueError("Invalid proof record")
            if any(not 0<abs(lit)<=var_count for lit in clause):
                raise ValueError("Variable outside the formula")
            last_id=index
            # Assume the conclusion false, and propagate the supplied clause IDs.
            true = {-literal for literal in clause}
            if any(-x in true for x in true):
                raise ValueError("Unexpected tautological conclusion")
            for pos, h in enumerate(hints):
                if not 0<h<index:
                    raise ValueError("Invalid premise identifier")
                premise = formula[h-1] if h<=clause_count else learned[h]
                remain = {lit for lit in premise if -lit not in true}
                if not remain:
                    if pos!=len(hints)-1:
                        raise ValueError("Premature contradiction")
                    break
                if len(remain)!=1:
                    raise ValueError(f"Premise {h} is not unit at addition {index}")
                lit = next(iter(remain))
                if lit in true:
                    raise ValueError("Premise already satisfied")
                true.add(lit)
            else:
                raise ValueError("Unit propagation did not reach a contradiction")
            learned[index]=clause
            proved_empty |= not clause
            steps+=len(hints)
    if not proved_empty:
        raise ValueError("No empty clause derived")
    print(f"p={p}: w2({k};{k})={n}, r_{k}({n-1})=r_{k}({n})={p*p+1}. "
          f"{clause_count} original clauses, {len(learned)} derived clauses, "
          f"{steps} propagation hints, {sum(1 for _ in progressions(k,n))} progressions.")

if __name__=="__main__":
    for prime in map(int,sys.argv[1:] or [13,19,23]):
        replay(prime)
