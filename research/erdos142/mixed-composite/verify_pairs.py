"""Check certificates using the fewest possible intermediate progression differences."""
import argparse
from verify_sparse import HERE, verify

PAIRS = {
    13: (3, 5),
    19: (3, 4),
    23: (4, 5),
    31: (3, 4),
    37: (3, 5),
    43: (3, 4),
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", required=True, help="Path to the drat-trim executable.")
    parser.add_argument("primes", nargs="*", type=int)
    args = parser.parse_args()
    for p in args.primes or PAIRS:
        filename = "p31.drat.xz" if p == 31 else f"pair{p}.drat.xz"
        verify(p, args.checker, (1, 2, *PAIRS[p], p), HERE/filename)
