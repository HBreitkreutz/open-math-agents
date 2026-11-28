"""Verify finite mixed van der Waerden certificates using explicit unit-propagation hints."""
from pathlib import Path
import lzma
import sys

from finite_progressions import check_witness, generate, progressions

HERE = Path(__file__).resolve().parent


def check_constructions(p):
    k, n = p + 2, p * (p + 1) + 3
    base = [j*p + 1 for j in range(1, p+1)]
    for endpoint in (n-2, n-1, n):
        holes = base + list(range(n-1, endpoint+1))
        if not check_witness(k, endpoint, len(holes), holes):
            raise ValueError(f"Invalid construction at {endpoint}")
        if endpoint-len(holes) != p*p+1:
            raise ValueError("Incorrect construction size")


def replay_hints(var_count, formula, stream):
    learned = {}
    clause_count = len(formula)
    last_id = clause_count
    proved_empty = False
    steps = 0
    for line in stream:
        if line.split(maxsplit=2)[1] == "d":
            continue
        nums = list(map(int, line.split()))
        split = nums.index(0)
        index, clause = nums[0], nums[1:split]
        hints = nums[split+1:-1]
        if nums[-1] != 0 or index <= last_id or not hints:
            raise ValueError("Invalid proof record")
        if any(not 0 < abs(lit) <= var_count for lit in clause):
            raise ValueError("Variable outside the formula")
        last_id = index
        # Falsify the conclusion. Each listed premise must now be unit or empty.
        true = {-lit for lit in clause}
        if any(-lit in true for lit in true):
            raise ValueError("Unexpected tautological conclusion")
        for pos, h in enumerate(hints):
            if not 0 < h < index:
                raise ValueError("Invalid premise identifier")
            premise = formula[h-1] if h <= clause_count else learned[h]
            remain = {lit for lit in premise if -lit not in true}
            if not remain:
                if pos != len(hints)-1:
                    raise ValueError("Premature contradiction")
                break
            if len(remain) != 1:
                raise ValueError(f"Premise {h} is not unit at addition {index}")
            lit = next(iter(remain))
            if lit in true:
                raise ValueError("Premise already satisfied")
            true.add(lit)
        else:
            raise ValueError("Unit propagation did not reach a contradiction")
        learned[index] = clause
        proved_empty |= not clause
        steps += len(hints)
    if not proved_empty:
        raise ValueError("No empty clause derived")
    return len(learned), steps


def replay(p):
    check_constructions(p)
    k, n = p+2, p*(p+1)+3
    var_count, formula = generate(k, n, p+1)
    with lzma.open(HERE/f"p{p}.rup.xz", "rt", encoding="ascii") as stream:
        count, steps = replay_hints(var_count, formula, stream)
    print(f"p={p}: w2({k};{k})={n}, r_{k}({n-2}..{n})={p*p+1}. "
          f"{len(formula)} original clauses, {count} derived clauses, "
          f"{steps} hints, {sum(1 for _ in progressions(k,n))} progressions.")


if __name__ == "__main__":
    for prime in map(int, sys.argv[1:] or [13,19,23]):
        replay(prime)
