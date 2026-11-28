"""Stream a checked LRAT trace into small modules of ordinary Lean proof terms."""
from pathlib import Path
import argparse
import lzma

STEPS = {
    13: (1,2,3,5,13), 19: (1,2,3,4,19), 23: (1,2,4,5,23),
    31: (1,2,3,4,31), 37: (1,2,3,5,37), 43: (1,2,3,4,43),
    47: (1,2,3,4,5,7,47),
}

def atom(literal):
    return f"P {literal}" if literal > 0 else f"¬P {-literal}"

def inputs(p):
    n, k, budget = p*(p+1)+3, p+2, p+1
    def counter(i,j):
        return 1+n+j+(budget+2)*i
    for d in STEPS[p]:
        for a in range(n-(k-1)*d):
            yield tuple(1+a+j*d for j in range(k)), f"b.ap {a} {d} (by decide) (by decide)"
    for i in range(n):
        yield (counter(i,0),), f"b.zero {i} (by decide)"
        for q in range(budget+1):
            yield (-counter(i,q+1),counter(i+1,q+1)), f"b.pass {i} {q} (by decide) (by decide)"
            yield (-counter(i,q),-(i+1),counter(i+1,q+1)), f"b.increment {i} {q} (by decide) (by decide)"
    yield (-counter(n,budget+1),), "b.bound"

def base_module(p):
    n,k,b = p*(p+1)+3,p+2,p+1
    hypotheses = " → ".join(f"(¬P (1+a+{j}*d))" for j in range(k))
    return f"""namespace Case{p}
def ctr (i j : Nat) := 1+{n}+j+{b+2}*i
structure Facts (P : Nat → Prop) : Prop where
  ap : ∀ a d : Nat, 0<d → a+{k-1}*d<{n} → {hypotheses} → False
  zero : ∀ i : Nat, i<{n} → (¬P (ctr i 0)) → False
  pass : ∀ i q : Nat, i<{n} → q<{b+1} → P (ctr i (q+1)) → (¬P (ctr (i+1) (q+1))) → False
  increment : ∀ i q : Nat, i<{n} → q<{b+1} → P (ctr i q) → P (i+1) → (¬P (ctr (i+1) (q+1))) → False
  bound : P (ctr {n} {b+1}) → False
end Case{p}
"""

def text_proof(path):
    return lzma.open(path,"rt",encoding="ascii") if path.suffix==".xz" else path.open(encoding="ascii")

def records(path):
    with text_proof(path) as stream:
        for line in stream:
            words=line.split()
            if words[1]=="d":
                yield None,None,[int(v) for v in words[2:-1]]
            else:
                nums=[int(v) for v in words]
                cut=nums.index(0)
                if nums[-1]!=0 or any(v<=0 for v in nums[cut+1:-1]):
                    raise ValueError("Only positive RUP hints are supported.")
                yield nums[0],tuple(nums[1:cut]),nums[cut+1:-1]

class Modules:
    def __init__(self,p,directory,chunk):
        self.p=p
        self.directory=directory
        self.chunk=chunk
        self.pending=[]
        self.size=0
        self.modules=[f"Case{p}Base"]
        directory.mkdir(parents=True,exist_ok=True)
        self.write(self.modules[0],base_module(p))
    def write(self,name,content):
        (self.directory/f"{name}.lean").write_text(content,encoding="utf-8",newline="\n")
    def add(self,decl):
        self.pending.append(decl)
        self.size+=len(decl)
        if self.size>=self.chunk or len(self.pending)>=1200:
            self.flush()
    def flush(self):
        if not self.pending: return
        mod=f"Case{self.p}Part{len(self.modules)-1:04}"
        content=(f"import {self.modules[-1]}\nset_option linter.unusedVariables false\nnamespace Case{self.p}\n\n"
                 +"\n\n".join(self.pending)+f"\n\nend Case{self.p}\n")
        self.write(mod,content)
        self.modules.append(mod)
        self.pending=[]
        self.size=0
    def finish(self,final):
        self.flush()
        name=f"Case{self.p}Unsat"
        self.write(name,f"import {self.modules[-1]}\nnamespace Case{self.p}\ntheorem contradiction {{P : Nat → Prop}} (b : Facts P) : False := c{final} b\n#print axioms contradiction\nend Case{self.p}\n")
        self.modules.append(name)
        (self.directory/"modules.txt").write_text("\n".join(self.modules)+"\n",encoding="ascii",newline="\n")

def emit(p,proof,out,chunk):
    original=list(inputs(p))
    last_base=len(original)
    used=set()
    for idx,clause,hints in records(proof):
        if idx is not None:
            used.update(h for h in hints if h<=last_base)
    modules=Modules(p,out,chunk)
    database={}
    for idx in sorted(used):
        clause,source=original[idx-1]
        database[idx]=clause
        proposition=" → ".join([*(atom(-lit) for lit in clause),"False"])
        modules.add(f"theorem c{idx} {{P : Nat → Prop}} (b : Facts P) : {proposition} :=\n  {source}")
    del original
    last=last_base
    actions=0
    propagations=0
    final=None
    for idx,clause,hints in records(proof):
        if idx is None:
            for h in hints: database.pop(h,None)
            continue
        if idx<=last or not hints: raise ValueError("Invalid learned clause identifier or empty hint list.")
        last=idx
        known={-lit:f"x{i}" for i,lit in enumerate(clause)}
        head=f"theorem c{idx} {{P : Nat → Prop}} (b : Facts P)"
        head+="".join(f" (x{j} : {atom(-l)})" for j,l in enumerate(clause))
        body=[]
        for j,h in enumerate(hints):
            premise=database[h]
            unassigned=[v for v in premise if -v not in known]
            if any(v in known for v in premise) or len(unassigned)>1:
                raise ValueError(f"Premise {h} is neither unit nor contradicted at {idx}.")
            unit=unassigned[0] if unassigned else 0
            args=["y" if lit==unit else known[-lit] for lit in premise]
            call=" ".join([f"c{h} b",*args])
            if unit>0:
                body.append(f"  let u{j} : {atom(unit)} := Classical.byContradiction (fun y => {call})")
            elif unit<0:
                body.append(f"  let u{j} : {atom(unit)} := fun y => {call}")
            else:
                if j!=len(hints)-1: raise ValueError("A contradiction preceded the final hint.")
                body.append("  "+call)
            if unit: known[unit]=f"u{j}"
        if unit: raise ValueError("No contradiction at the final hint.")
        modules.add(head+" : False :=\n"+"\n".join(body))
        database[idx]=clause
        actions+=1
        propagations+=len(hints)
        if not clause:
            final=idx
            break
    if final is None: raise ValueError("The trace did not derive the empty clause.")
    modules.finish(final)
    print(f"p={p}: {len(used)} input clauses, {actions} learned clauses, {propagations} propagation hints, {len(modules.modules)} modules.",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int,choices=STEPS)
    parser.add_argument("proof",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--chunk",type=int,default=400000,help="Approximate maximum characters per generated module.")
    args=parser.parse_args()
    emit(args.p,args.proof,args.out,args.chunk)
