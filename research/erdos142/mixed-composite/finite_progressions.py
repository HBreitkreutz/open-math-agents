"""Translate the finite progression transversal problem into Boolean clauses."""
def progressions(k, n):
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(1, n - (k - 1) * d + 1):
            yield list(range(a, a + k*d, d))

def generate(k, n, budget, steps=None):
    selected = set(steps) if steps is not None else set(range(1,(n-1)//(k-1)+1))
    clauses = [edge for edge in progressions(k,n) if edge[1]-edge[0] in selected]
    total = n
    def negate(lit):
        return (not lit) if isinstance(lit, bool) else -lit
    def clause(*lits):
        if not any(x is True for x in lits):
            clauses.append([x for x in lits if x is not False])

    for step in range(1, (n - 1) // (k - 1) + 1):
        if step not in selected:
            continue
        lines = [range(a,n+1,step) for a in range(1,step+1)]
        minimum = sum(len(line)//k for line in lines)
        for line in lines:
            length = len(line)
            cap = budget - minimum + length//k
            if cap >= length:
                continue
            lower = [i//k for i in range(length+1)]
            upper = [min(i,cap-(length-i)//k) for i in range(length+1)]
            if any(lo>hi for lo,hi in zip(lower,upper)):
                return total,[[]]
            offset = []
            for lo,hi in zip(lower,upper):
                offset.append(total-lo)
                total += hi-lo
            def ge(i,j):
                if j <= lower[i]:
                    return True
                if j > upper[i]:
                    return False
                return offset[i]+j
            for i,point in enumerate(line):
                for j in range(max(1,lower[i]),upper[i]+3):
                    cur, prev, one = ge(i+1,j), ge(i,j), ge(i,j-1)
                    clause(negate(prev),cur)
                    clause(negate(one),-point,cur)
                    clause(negate(cur),prev,point)
                    clause(negate(cur),one)
            for i in range(length+1):
                for j in range(i+k,length+1,k):
                    for t in range(lower[i],upper[i]+1):
                        clause(negate(ge(i,t)),ge(j,t+(j-i)//k))
    return total,clauses

def check_witness(k,n,budget,holes):
    assert len(set(holes))==len(holes)<=budget
    assert all(1<=x<=n for x in holes)
    holes = set(holes)
    return all(not holes.isdisjoint(edge) for edge in progressions(k,n))
