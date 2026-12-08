#!/usr/bin/env python3
"""Native compressed checker for the single cycle-05 frozen C7 construction."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
import argparse
import copy
import gzip
import hashlib
import json
import runpy
import sys

WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
DATA = ROOT / "benchmark/upstream/data"
MANIFEST = ROOT / "data/singleton-pins.json"
PIN = "61158653888f146d079c2b8e6b43ac394f924e28f5f619ea4f059fde7fd8a9c4"
BASE_AUDIT = "a6a02aac996c505116b8c7387adf02aef836c1353f75d8c408bc225ab2bbdd25"
EDIT_AUDIT = "5c2524fd2233b53a5f3e8bde80013e2b1e55ffaa7878befb34a2a87985a42b90"
LABELS = "BNADOHV"
FIXED = frozenset("BOHV")
REL = {p for x in "BO BH BV NA ND NO NH NV AD AH DV".split() for p in (x,x[::-1])}
FLIP = str.maketrans("ADHV","DAVH")
WIDTHS = (40,80,55,40,80,55,175,40,80,55)
LIMIT = 7**5


class Invalid(ValueError):
    pass


def require(test, message):
    if not test:
        raise Invalid(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def uncompress(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def pins():
    require(digest(MANIFEST) == PIN, "freeze manifest pin")
    for name, sha in read(MANIFEST)["files"].items():
        require(digest(ROOT/name) == sha, f"frozen input pin {name}")
    for name, sha in {"base-audit-04.py": BASE_AUDIT, "verify-repair-03.py": EDIT_AUDIT}.items():
        require(digest(WORK/name) == sha, f"foundation helper pin {name}")


def digits(x):
    return tuple(x//7**i%7 for i in range(5))


def encode(ds):
    return sum(d*7**i for i,d in enumerate(ds))


def near(x,y):
    return all((a-b)%7 in (0,1,6) for a,b in zip(digits(x),digits(y)))


def phase_map(x):
    a,b,c,d,e = digits(x)
    return encode((a,(2-c)%7,e,b,(2-d)%7))


def phase_far(states):
    return 0 in states or (3 not in states and states.count(2)%2 == 1)


def all_near(words, other):
    return all(near(x,y) for x,y in zip(words,other))


def neighborhood(f):
    mask = 0
    for p in f:
        for d in product(*[[(x+t)%7 for t in (-1,0,1)] for x in digits(p)]):
            mask |= 1 << encode(d)
    return mask


def mask_has(m,x):
    return (m>>x)&1


class Foundation:
    def __init__(self):
        # The pinned helper audits the base, the two-leaf exchange and the sparse edit.
        env = runpy.run_path(str(WORK/"base-audit-04.py"))
        self.source = env["env"]["cert"]
        self.witness = env["env"]["witness"]
        self.factors = tuple(map(frozenset,env["factors"]))
        self.key2 = frozenset(env["d"])
        self.phase_inverse = {phase_map(x): x for x in range(LIMIT)}
        require(len(self.phase_inverse)==LIMIT,"flat phase map bijective")
        self.near_masks = tuple(map(neighborhood,self.factors))
        even = self.near_masks[1]
        odd = self.near_masks[2] | self.near_masks[3]
        self.flag = tuple(mask_has(even,x)+2*mask_has(odd,x) for x in range(LIMIT))
        self.states = tuple(self.flag[phase_map(x)] for x in range(LIMIT))
        self.deleted = frozenset(tuple(w) for _,w in self.witness["deleted"])
        self.added = frozenset(tuple(w) for _,w in self.witness["inserted"])
        self.validate_repair(self.deleted,self.added)
        flat = uncompress(DATA/"side_codes.json.gz")
        self.rows = {}
        self.old = {2:(len(self.key2),sum(phase_far([self.flag[x] for x in w]) for w in self.key2))}
        self.audit_rows(flat)
        self.new = dict(self.old)
        j,q = self.old[9]
        self.new[9] = (j-len(self.deleted)+len(self.added),
                       q-sum(map(self.score,self.deleted))+sum(map(self.score,self.added)))
        require(self.new[9] == (j,q+1), "physical repair multiplicities")
        print("Verified physical flat multiplicities:", self.new)

    def score(self,w):
        return phase_far([self.states[x] for x in w])

    def validate_repair(self,deleted,added):
        require(all(len(w)==9 for w in deleted|added), "repair width")
        # Exact original-row incidence from direct factor products, independent of search.
        # Row dictionaries are available from the already pinned literal source.
        raw = uncompress(DATA/"side_codes.json.gz")["9"]
        rows = [[("BNADOHVZ").index(a) for a in w] for w in raw]
        for i,j,f in self.source["edits"]["9"]:
            rows[i][j]=f
        require(len(rows)==14189, "complete key-9 row count")
        for w in deleted:
            require(sum(all(x in self.factors[f] for x,f in zip(w,row)) for row in rows)==1,
                    "deleted word membership")
        for a,b in combinations(sorted(added),2):
            require(not all_near(a,b),"insertions conflict")
        for w in added:
            hit = [{f:tuple(y for y in block if near(x,y)) for f,block in enumerate(self.factors)}
                   for x in w]
            for i,row in enumerate(rows):
                require(not all(x in self.factors[f] for x,f in zip(w,row)),
                        "inserted word already present")
                for blocker in product(*(j[f] for j,f in zip(hit,row))):
                    require(blocker in deleted, f"retained blocker in row {i}: {blocker}")
        require(len(deleted)==len(added)==2, "exact sparse repair")

    def audit_rows(self, flat):
        n = len(self.factors)
        masks = tuple(sum(1<<x for x in f) for f in self.factors)
        for f in self.factors:
            require(all(not near(a,b) for a,b in combinations(f,2)), "physical factor independence")
        incompatible = [tuple(i for i,m in enumerate(masks) if h&m) for h in self.near_masks]
        weights = []
        for f in self.factors:
            hist = Counter(self.states[x] for x in f)
            weights.append((len(f),len(f)-hist[0],hist[1]+hist[2],hist[1]-hist[2]))
        total_pairs = 0
        for k in range(3,10):
            rows = [[("BNADOHVZ").index(a) for a in w] for w in flat[str(k)]]
            require(all(len(w)==k for w in rows), f"row width key {k}")
            for i,j,f in self.source["edits"][str(k)]:
                require(0<=i<len(rows) and 0<=j<k and 0<=f<n, "side edit index")
                rows[i][j] = f
            cols = [[0]*n for _ in range(k)]
            for i,row in enumerate(rows):
                for col,f in zip(cols,row):
                    col[f] |= 1<<i
            # Each sum is a union of disjoint row-ID masks.
            conflict = [[sum(col[g] for g in incompatible[f]) for f in range(n)] for col in cols]
            stats = [0,0]
            for i,row in enumerate(rows):
                hits = (1<<len(rows))-1
                for col,f in zip(conflict,row):
                    hits &= col[f]
                require(hits==1<<i,f"side row separation key {k} row {i}")
                j,u,v,d = (prod(weights[f][t] for f in row) for t in range(4))
                require((v-d)%2==0, "side parity integrality")
                stats[0] += j
                stats[1] += j-u+(v-d)//2
            self.old[k] = tuple(stats)
            self.rows[k] = tuple(map(tuple,rows))
            total_pairs += len(rows)*(len(rows)-1)//2
        require(self.old == {int(k):tuple(map(int,v)) for k,v in self.source["sideCounts"].items()},
                "original physical multiplicities")
        require(total_pairs==110168669, "original side pair coverage")
        print("Original side pair coverage:", total_pairs)

    def locate_flat(self,k,free,w,edited):
        flags = [self.flag[x] for x in w]
        if len(w)!=k or phase_far(flags)!=free:
            return None
        if k==2:
            return {"row":"physical-2","flags":flags} if w in self.key2 else None
        source = tuple(self.phase_inverse[x] for x in w)
        if edited and k==9:
            if source in self.deleted:
                return None
            if source in self.added:
                return {"row":"repair","flags":flags}
        for i,row in enumerate(self.rows[k]):
            if all(x in self.factors[f] for x,f in zip(source,row)):
                return {"row":i,"flags":flags}
        return None

    def sample_flat(self,k,free,edited):
        if k==2:
            return min(w for w in self.key2 if phase_far([self.flag[x] for x in w])==free)
        if edited and k==9:
            for w in sorted(self.added):
                if self.score(w)==free:
                    return tuple(map(phase_map,w))
        # A four-state suffix table prunes every branch unable to realize the desired parity.
        def combine(a,b):
            if a==0 or b==0:
                return 0
            if a==3 or b==3:
                return 3
            return 1 if a==b else 2
        for row in self.rows[k]:
            pools = [sorted(self.factors[f]) for f in row]
            suffix = [{1} for _ in range(k+1)]
            for i in range(k-1,-1,-1):
                suffix[i] = {combine(self.states[x],a) for x in pools[i] for a in suffix[i+1]}
            def walk(i,state,prefix):
                if not any((combine(state,a) in (0,2))==free for a in suffix[i]):
                    return None
                if i==k:
                    return None if edited and k==9 and prefix in self.deleted else prefix
                for x in pools[i]:
                    answer = walk(i+1,combine(state,self.states[x]),prefix+(x,))
                    if answer is not None:
                        return answer
                return None
            answer = walk(0,1,())
            if answer is not None:
                return tuple(map(phase_map,answer))
        raise Invalid("positive flat port has no witness")


@dataclass(eq=False, frozen=True)
class Expr:
    kind: str
    args: tuple
    width: int
    mass: int


def box(expressions):
    expressions = tuple(expressions)
    return Expr("product",expressions,sum(e.width for e in expressions),
                prod(e.mass for e in expressions))


def union(expressions,width):
    expressions = tuple(expressions)
    require(all(e.width==width for e in expressions), "disjoint union width")
    return Expr("union",expressions,width,sum(e.mass for e in expressions))


@dataclass
class Node:
    key: tuple
    frame: tuple
    ports: dict
    width: int
    ordinary: bool


def rule_sep(a,b):
    return len(a)==len(b) and any(x+y in REL for x,y in zip(a,b))


def check_rules(rules):
    s2 = rules["S2a"]
    require(set(s2["N"])=={"NN","AA","AD","DA","DD"} and
            set(s2["A"])|set(s2["D"])=={"AN","DN","NA","ND"},
            "ordinary neutral/odd parity recurrence")
    require({word.translate(FLIP) for word in REL}==REL, "flip preserves separation")
    for name,arity in (("S2a",2),("S3b",3)):
        rule = rules[name]
        require(set(rule)==set(LABELS),f"{name} port labels")
        for a in LABELS:
            require(len(set(rule[a]))==len(rule[a]),f"{name} duplicates")
            require(all(len(w)==arity and set(w)<=set(LABELS) for w in rule[a]), f"{name} encoding")
            require(all(rule_sep(x,y) for x,y in combinations(rule[a],2)),f"{name} internal separation")
            for b in LABELS:
                if a+b in REL:
                    require(all(rule_sep(x,y) for x,y in product(rule[a],rule[b])),
                            f"{name} required separation {a+b}")
    k4 = rules["K4a"]
    require(all(len(w)==4 and set(w)<=set(LABELS) for w in k4), "terminal label code encoding")
    require(all(rule_sep(a,b) for a,b in combinations(k4,2)), "terminal label code")


def substitution(rule,children):
    width = sum(c.width for c in children)
    return {p:union((box(c.ports[a] for c,a in zip(children,w)) for w in rule[p]),width)
            for p in LABELS}


class Native:
    def __init__(self, foundation, rect, rules, edited):
        self.f = foundation
        self.rect = rect
        self.rules = rules
        self.edited = edited
        self.side = foundation.new if edited else foundation.old
        self.nodes = []
        self.raw = []
        self.build()
        self.reps = []
        for ids in rect["representations"]:
            require(len(ids) in (1,3) and all(type(i) is int and 0<=i<len(self.raw) for i in ids),
                    "terminal representation reference")
            ids = tuple(self.raw[i] for i in ids)
            ns = [self.nodes[i] for i in ids]
            if len(ids)==3:
                require(tuple(n.width for n in ns)==(40,80,55), "ternary widths")
                ports = substitution(rules["S3b"],ns)
            else:
                ports = ns[0].ports
            self.reps.append((ids,ports))
        self.tokens = []
        for r,p in rect["tokens"]:
            require(type(r) is int and 0<=r<len(self.reps) and p in LABELS,"token reference")
            ids,ports = self.reps[r]
            expr = ports[p]
            require(expr.mass>0,"positive terminal port")
            self.tokens.append((ids,p,expr))
        self.port_sep = [[self.token_sep(i,j) for j in range(len(self.tokens))]
                         for i in range(len(self.tokens))]

    def book_part(self,left,mode,free):
        l = self.nodes[left]
        if mode=="own":
            return union([l.ports[p] for p in ("AD" if free else "N")],l.width)
        require(l.ordinary and l.width%5==0 and l.width//5 in self.side,"flat ordinary frame")
        k = l.width//5
        j,q = self.side[k]
        return Expr("flat",(k,free),l.width,q if free else j-q)

    def build(self):
        canonical = {}
        for raw,(op,*args) in enumerate(self.rect["nodes"]):
            arity = {"b":0,"f":1,"p":2,"h":3}.get(op)
            require(arity is not None and len(args)==arity+(2 if op=="h" else 0),"node encoding")
            require(all(type(i) is int and 0<=i<raw for i in args[:arity]),"node topological order")
            mode = args[arity:]
            require(all(m in ("own","flat") for m in mode), "invalid side mode")
            key = (op,*(self.raw[i] for i in args[:arity]),*mode)
            if key in canonical:
                self.raw.append(canonical[key])
                continue
            ids = key[1:1+arity]
            if op=="b":
                ports = {p:Expr("factor",(i,),5,len(self.f.factors[i])) for i,p in enumerate(LABELS)}
                frame,width,ordinary = ("base",False),5,True
            elif op=="f":
                l = self.nodes[ids[0]]
                ports = {p:l.ports[p.translate(FLIP)] for p in LABELS}
                frame = (*l.frame[:-1],not l.frame[-1])
                width,ordinary = l.width,l.ordinary
            else:
                l,r = map(self.nodes.__getitem__,ids[:2])
                width = l.width+r.width
                ordinary = op=="p" and l.ordinary and r.ordinary
                frame = ("p",*ids[:2],False)
                ports = substitution(self.rules["S2a"],[l,r])
                if op=="h":
                    source = self.nodes[ids[2]]
                    require(source.width==l.width and source.frame==l.frame,
                            f"bad neutral source frame at raw node {raw}")
                    h,v = mode
                    ports["N"] = union([box((source.ports["N"],r.ports["N"])),
                                        box((self.book_part(ids[0],h,True),r.ports["D"])),
                                        box((self.book_part(ids[0],v,True),r.ports["A"]))],width)
                    ports["A"] = union([box((source.ports["A"],r.ports["N"])),
                                        box((self.book_part(ids[0],h,False),r.ports["D"]))],width)
                    ports["D"] = union([box((source.ports["D"],r.ports["N"])),
                                        box((self.book_part(ids[0],v,False),r.ports["A"]))],width)
            canonical[key] = len(self.nodes)
            self.raw.append(len(self.nodes))
            self.nodes.append(Node(key,frame,ports,width,ordinary))

    @cache
    def mixed_sep(self,i,a,j,b):
        if a+b not in REL:
            return False
        if i==j:
            return True
        u,v = self.nodes[i],self.nodes[j]
        if u.width!=v.width or u.frame!=v.frame:
            return False
        if a in FIXED or b in FIXED:
            return True
        l,r = u.key,v.key
        if l[0]==r[0]=="f":
            return self.mixed_sep(l[1],a.translate(FLIP),r[1],b.translate(FLIP))
        if l[0] not in ("p","h") or r[0] not in ("p","h") or l[1:3]!=r[1:3]:
            return False
        ls,lh,lv = l[3:] if l[0]=="h" else (l[1],"own","own")
        rs,rh,rv = r[3:] if r[0]=="h" else (r[1],"own","own")
        if {a,b}=={"A","N"} and lh!=rh:
            return False
        if {a,b}=={"D","N"} and lv!=rv:
            return False
        return self.mixed_sep(ls,a,rs,b)

    def token_sep(self,i,j):
        ids,a,e = self.tokens[i]
        ids2,b,e2 = self.tokens[j]
        if e.width!=e2.width:
            return False
        if ids==ids2:
            return a+b in REL
        return len(ids)==len(ids2)==1 and self.mixed_sep(ids[0],a,ids2[0],b)

    def parent_paths(self):
        for i,parent in enumerate(self.rect["parents"]):
            require(len(parent)==8 and type(parent[7]) is int and
                    0<=parent[7]<len(self.rect["templates"]),"terminal parent")
            pre = tuple(parent[:7])
            tails = [(j,tuple(self.rect["tail_triples"][j]))
                     for j in self.rect["templates"][parent[7]]]
            require(bool(tails),"empty terminal parent")
            for _,t in tails:
                ids = pre+t
                require(len(ids)==10 and all(type(a) is int and 0<=a<len(self.tokens) for a in ids),
                        "terminal path encoding")
                require(tuple(self.tokens[a][2].width for a in ids)==WIDTHS,"terminal alignment")
            yield i,pre,tails

    def verified_mass(self):
        groups = list(self.parent_paths())
        mass = nrect = prefix_pairs = tail_pairs = unresolved = 0
        sep = self.port_sep
        def separated(a,b):
            return any(sep[x][y] for x,y in zip(a,b))
        for i,pre,tails in groups:
            nrect += len(tails)
            # Each rectangle is counted by its full native Cartesian product.
            mass += sum(prod(self.tokens[a][2].mass for a in pre+t) for _,t in tails)
            for (_,a),(_,b) in combinations(tails,2):
                require(separated(a,b),f"failed terminal separation within parent {i}")
                tail_pairs += 1
            for j,earlier,old in groups[:i]:
                if separated(pre,earlier):
                    prefix_pairs += len(tails)*len(old)
                else:
                    unresolved += 1
                    for (_,a),(_,b) in product(tails,old):
                        require(separated(a,b), f"failed terminal separation parents {i},{j}")
                        tail_pairs += 1
        require((nrect,unresolved,tail_pairs)==(22001,4571,379320),"terminal proof coverage")
        require(prefix_pairs+tail_pairs==nrect*(nrect-1)//2,"terminal pair accounting")
        return mass, (nrect,prefix_pairs,tail_pairs)

    def sample(self,e):
        require(e.mass>0,"sample nonempty expression")
        if e.kind=="factor":
            return (min(self.f.factors[e.args[0]]),)
        if e.kind=="flat":
            return self.f.sample_flat(*e.args,self.edited)
        if e.kind=="union":
            return self.sample(next(child for child in e.args if child.mass))
        return tuple(x for child in e.args for x in self.sample(child))

    def locate(self,e,w):
        if len(w)*5!=e.width or not e.mass:
            return None
        if e.kind=="factor":
            return {"factor":e.args[0]} if w[0] in self.f.factors[e.args[0]] else None
        if e.kind=="flat":
            return self.f.locate_flat(*e.args,w,self.edited)
        if e.kind=="union":
            for i,child in enumerate(e.args):
                p = self.locate(child,w)
                if p is not None:
                    return {"term":i,"path":p}
            return None
        paths = []
        start = 0
        for child in e.args:
            stop = start+child.width//5
            p = self.locate(child,w[start:stop])
            if p is None:
                return None
            paths.append(p)
            start = stop
        return {"product":paths}

    def fixture(self):
        i,t,forced_slot = 102,17,2
        pre,tails = [(pre,tails) for row,pre,tails in self.parent_paths() if row==i][0]
        tail = next(a for j,a in tails if j==t)
        tokens = pre+tail
        patched_word = next(w for r,w in self.f.witness["inserted"] if r==137)
        target = tuple(map(phase_map,patched_word))+(972,37)
        blocks = []
        for j,token in enumerate(tokens):
            expr = self.tokens[token][2]
            word = target if j==forced_slot else self.sample(expr)
            path = self.locate(expr,word)
            require(path is not None, f"native fixture slot {j}")
            blocks.append({"token":token,"packed":list(word),"path":path})
        fixture = {"parent":i,"tail":t,"blocks":blocks,
                   "word":"".join(str(d) for block in blocks for x in block["packed"] for d in digits(x))}
        self.verify_fixture(fixture)
        return fixture

    def verify_fixture(self,fixture):
        i,t = fixture["parent"],fixture["tail"]
        require(type(i) is int and 0<=i<len(self.rect["parents"]),"fixture parent index")
        parent = self.rect["parents"][i]
        require(t in self.rect["templates"][parent[7]],"fixture tail not in parent")
        tokens = parent[:7]+self.rect["tail_triples"][t]
        blocks = fixture["blocks"]
        require(len(blocks)==len(tokens)==10,"fixture needs ten paths")
        for j,(token,block) in enumerate(zip(tokens,blocks)):
            expr = self.tokens[token][2]
            w = tuple(block["packed"])
            require(block["token"]==token and all(type(x) is int and 0<=x<LIMIT for x in w),
                    f"fixture block {j} encoding")
            proof = self.locate(expr,w)
            require(proof is not None and proof==block["path"], f"native membership or phase path at slot {j}")
        word = "".join(str(d) for block in blocks for x in block["packed"] for d in digits(x))
        require(len(word)==700 and word==fixture["word"],"native residue word mismatch")


def control(name,needle,fn):
    try:
        fn()
    except Invalid as e:
        require(needle in str(e), f"{name} rejected for unexpected reason: {e}")
        print(f"REJECT [{name}]: {e}")
        return
    raise Invalid(f"corruption accepted: {name}")


def corruptions(f,candidate,rect,rules,fixture):
    cases = read(WORK/"corruptions-05.json")
    restore = cases["retained_blocker"]["restore_deleted_row"]
    target_blocker = next(tuple(w) for i,w in f.witness["deleted"] if i==restore)
    control("retained blocker","retained blocker",
            lambda: f.validate_repair(f.deleted-{target_blocker},f.added))
    changed = copy.deepcopy(fixture)
    def find_repair(obj):
        if isinstance(obj,dict):
            if obj.get("row")=="repair":
                return obj
            for value in obj.values():
                found = find_repair(value)
                if found is not None:
                    return found
        if isinstance(obj,list):
            for value in obj:
                found = find_repair(value)
                if found is not None:
                    return found
        return None
    phase = cases["wrong_phase"]
    p = find_repair(changed["blocks"][phase["fixture_slot"]]["path"])
    require(p is not None,"corruption target missing native repair")
    p["flags"][phase["flag_index"]] ^= phase["xor"]
    control("wrong phase","phase path",lambda: candidate.verify_fixture(changed))
    changed = copy.deepcopy(rect)
    frame = cases["bad_frame"]
    changed["nodes"][frame["raw_node"]][3] = frame["neutral_source"]
    control("bad frame","bad neutral source frame",lambda: Native(f,changed,rules,True))
    changed = copy.deepcopy(rect)
    separation = cases["failed_terminal_separation"]
    template = changed["templates"][changed["parents"][separation["parent"]][7]]
    template[separation["overwrite_tail_index"]] = template[separation["copy_tail_index"]]
    control("failed terminal separation","failed terminal separation within parent",
            lambda: Native(f,changed,rules,True).verified_mass())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-fixture",action="store_true")
    options = parser.parse_args()
    require(__debug__,"run with Python assertions enabled")
    pins()
    comparer = read(ROOT/"data/singleton-comparison.json")
    f = Foundation()
    rect = uncompress(DATA/"rectangles.json.gz")
    rules = read(DATA/"rules.json")
    check_rules(rules)
    old_model = Native(f,rect,rules,False)
    old,cover = old_model.verified_mass()
    candidate = Native(f,rect,rules,True)
    new,cover_new = candidate.verified_mass()
    require(cover==cover_new,"matched prefix and tail proof accounting")
    require(old==int(f.source["M"]), "exact baseline mass")
    require(new==int(comparer["M"]) and new>old, "exact candidate comparison")
    require(f.new=={int(k):tuple(map(int,v)) for k,v in comparer["sideCounts"].items()},
            "independent side count comparison")
    scale = 10**21000
    for m,value in ((old,f.source["root"]),(new,comparer["root"])):
        q = int(value.replace(".",""))
        require(q**700 < m*scale < (q+1)**700,"strict 700th-root enclosure")
    filename = WORK/"membership-05.json"
    if options.write_fixture:
        filename.write_text(json.dumps(candidate.fixture(),indent=2)+"\n")
    fixture = read(filename)
    candidate.verify_fixture(fixture)
    require(candidate.locate(candidate.tokens[45][2],tuple(fixture["blocks"][2]["packed"])) is not None
            and old_model.locate(old_model.tokens[45][2],tuple(fixture["blocks"][2]["packed"])) is None,
            "lifted target must be new in witnessed port")
    corruptions(f,candidate,rect,rules,fixture)
    print("PASS native fixture: 700 coordinates, ten verified paths")
    print("PASS terminal: rectangles, prefix-discharged pairs, tail-checked pairs =",cover)
    print("M_baseline =",old)
    print("M_new =",new)
    print("M_new - M_baseline =",new-old)
    print("Strict root interval:",comparer["root"],"to",
          f"{int(comparer['root'].replace('.',''))+1:031d}"[:1]+"."+
          f"{int(comparer['root'].replace('.',''))+1:031d}"[1:])
    print("Peak RSS bytes on macOS:",getrusage(RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    try:
        main()
    except (Invalid,AssertionError) as e:
        print(f"REJECT: {e}",file=sys.stderr)
        sys.exit(1)
