#!/usr/bin/env python3
"""Native checker for the one admitted cycle-07 guarded family."""

import argparse
import copy
from functools import cache
import hashlib
from itertools import combinations
import json
from math import prod
from pathlib import Path
import runpy
from resource import RUSAGE_SELF, getrusage
import sys

WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
MANIFEST = ROOT / "data/family-pins.json"
MANIFEST_SHA = "5dc7ab8f390e5ee8addaa7bfc1295489526ed151edd32486291a0b6bb4543aa3"
CERTIFICATE = WORK / "family-certificate-07.json"
MEMBER = WORK / "membership-07.json"
CORRUPTIONS = WORK / "corruptions-07.json"
FAMILY_SPEC = WORK / "family-candidate-06.json"
COLUMNS = (4,5)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def write(path,obj):
    path.write_text(json.dumps(obj,indent=2)+"\n")


def pins():
    need(__debug__,"run Python with assertions enabled")
    need(digest(MANIFEST)==MANIFEST_SHA,"cycle-07 manifest pin")
    for name,sha in read(MANIFEST)["files"].items():
        need(digest(ROOT/name)==sha,f"frozen input pin {name}")


def compose(context,pair,stationary):
    w = [None]*9
    for i,x in zip(stationary,context,strict=True):
        w[i] = x
    for i,x in zip(COLUMNS,pair,strict=True):
        w[i] = x
    return tuple(w)


class Family:
    def __init__(self, original, arch, spec, review):
        self.original = original
        self.arch = arch
        self.spec = spec
        self.review = review
        self.factors = original.factors
        self.stationary = tuple(spec["contexts"]["columns_zero_based"])
        self.stationary_ids = tuple(spec["contexts"]["factor_ids"])
        need(tuple(spec["variable_columns_zero_based"])==COLUMNS, "frozen moving columns")
        need(sorted(self.stationary+COLUMNS)==list(range(9)), "stationary projection partition")
        self.context_factors = tuple(self.factors[i] for i in self.stationary_ids)
        self.deletions = {entry["row"]:tuple(entry["packed_pair"]) for entry in spec["delete"]}
        self.insertions = {entry["row"]:tuple(entry["packed_pair"]) for entry in spec["insert"]}
        need(set(self.deletions)==set(self.insertions)=={136,137}, "frozen repair rows")
        self.incidence = self.audit(self.deletions)
        counts = [(sum(self.state(x)==1 for x in f),sum(self.state(x)==2 for x in f))
                  for f in self.context_factors]
        self.even,self.odd = 1,0
        for e,o in counts:
            self.even,self.odd = self.even*e+self.odd*o,self.odd*e+self.even*o
        signed = prod(e-o for e,o in counts)
        total = prod(e+o for e,o in counts)
        need((self.even,self.odd)==((total+signed)//2,(total-signed)//2), "parity counting agreement")
        need(self.odd==spec["contexts"]["count"]==review["disjoint_odd_contexts"], "family size")
        need(self.even==review["disjoint_even_contexts_with_score_loss"], "excluded even size")

        def net(parity):
            def score(pair):
                return self.arch["phase_far"]([parity,*map(self.state,pair)])
            return sum(map(score,self.insertions.values()))-sum(map(score,self.deletions.values()))

        need(net(1)==-1 and net(2)==review["score_per_odd_context"]==1, "exact phase score changes")
        self.singleton = tuple(next(w for i,w in original.witness["inserted"] if i==137))
        old_context = self.context(self.singleton)
        need(self.guard(old_context), "singleton included in family once")
        for row,w in original.witness["inserted"]:
            need(tuple(w)==self.word(old_context,self.insertions[row]),"singleton insertion subset")
        for row,w in original.witness["deleted"]:
            need(tuple(w)==self.word(old_context,self.deletions[row]),"singleton deletion subset")

        # Keep the verified singleton in original.new. The family starts once from original.old.
        self.old = original.old
        self.new = dict(self.old)
        j,q = self.old[9]
        self.new[9] = (j,q+self.odd*net(2))
        need(self.new[9]==(int(spec["exact_J9_after"]),int(spec["exact_Q9_after"])),
             "native family side counts")
        print("PASS exact projected incidence over",len(original.rows[9]),"rows per insertion")
        print("PASS phase DP: odd",self.odd,"even",self.even,"family J9,Q9",self.new[9])

    def context(self,w):
        return tuple(w[i] for i in self.stationary)

    def word(self,c,pair):
        return compose(c,pair,self.stationary)

    def state(self,x):
        return self.original.states[x]

    def guard(self,c):
        return len(c)==len(self.context_factors) and all(x in f for x,f in zip(c,self.context_factors)) and (
            all(self.state(x) in (1,2) for x in c) and sum(self.state(x)==2 for x in c)%2==1)

    def admitted_context(self,c):
        need(self.guard(c),"stationary context fails odd one-flag guard")
        return c

    @cache
    def hit_points(self,x,f):
        return frozenset(y for y in self.factors[f] if self.arch["near"](x,y))

    @cache
    def supports(self,j,f):
        return frozenset(x for x in self.context_factors[j] if self.hit_points(x,f))

    def audit(self,deletions):
        rows = self.original.rows[9]
        need(len(rows)==14189,"full projected source-row count")
        near = self.arch["near"]
        for row,pair in deletions.items():
            need(tuple(rows[row][j] for j in self.stationary)==self.stationary_ids,
                 f"stationary factors differ in deletion row {row}")
            need(all(x in self.factors[rows[row][j]] for j,x in zip(COLUMNS,pair)),
                 f"deletion outside original row {row}")
        one,two = self.insertions.values()
        need(any(not near(x,y) for x,y in zip(one,two)), "same-context inserted signatures conflict")
        need(all(all(not near(x,y) for x,y in combinations(f,2)) for f in self.context_factors),
             "stationary factors must be independent")
        all_incidence = []
        # Fixed-column hit sets and stationary supports are exact Cartesian projections.
        # The independent incidence receipt lists the target first, then its repair.
        for assigned in (137,136):
            pair = self.insertions[assigned]
            incidence = {}
            for r,row in enumerate(rows):
                moving = tuple(self.hit_points(x,row[j]) for j,x in zip(COLUMNS,pair))
                if not all(moving):
                    continue
                supports = tuple(self.supports(i,row[j]) for i,j in enumerate(self.stationary))
                if not all(supports):
                    continue
                # If a projected membership exists, at least one new word is not fresh.
                fresh = not (all(x in self.factors[row[j]] for j,x in zip(COLUMNS,pair))
                             and all(f & self.factors[row[j]]
                                     for f,j in zip(self.context_factors,self.stationary)))
                need(fresh,f"inserted signature already in row {r}")
                need(r in deletions and moving==tuple(frozenset({x}) for x in deletions[r]),
                     f"incorrect blocker in row {r} for insertion {pair}")
                need(supports==self.context_factors and
                     tuple(row[j] for j in self.stationary)==self.stationary_ids,
                     f"blocker not unique at identical context in row {r}")
                incidence[str(r)] = list(deletions[r])
            all_incidence.append(incidence)
        need(all_incidence==self.review["candidate_words_and_exhaustive_source_row_incidence"],
             "projected blockers disagree with independent incidence")
        return all_incidence

    def locate_flat(self,k,free,w,edited):
        if k!=9 or not edited:
            return self.original.locate_flat(k,free,w,edited)
        if len(w)!=9:
            return None
        flags = [self.original.flag[x] for x in w]
        if self.arch["phase_far"](flags)!=free:
            return None
        source = tuple(self.original.phase_inverse[x] for x in w)
        context = self.context(source)
        if self.guard(context):
            pair = tuple(source[i] for i in COLUMNS)
            if pair in self.deletions.values():
                return None
            for row,new in self.insertions.items():
                if pair==new:
                    return {"row":"guarded-family","repaired_row":row,"context":list(context),"flags":flags}
        return self.original.locate_flat(k,free,w,False)

    def sample_flat(self,k,free,edited):
        if k!=9 or not edited:
            return self.original.sample_flat(k,free,edited)
        row = 137 if free else 136
        return self.lift(self.word(self.new_context(),self.insertions[row]))

    def lift(self,w):
        return tuple(map(self.arch["phase_map"],w))

    def new_context(self):
        old = self.context(self.singleton)
        for i,f in enumerate(self.context_factors):
            for x in sorted(f):
                if x!=old[i] and self.state(x)==self.state(old[i]):
                    return self.admitted_context(old[:i]+(x,)+old[i+1:])
        raise ValueError("no alternate same-phase context")


def expected_consumers(rect):
    widths = []
    result = []
    family = digest(FAMILY_SPEC)
    for i,(op,*args) in enumerate(rect["nodes"]):
        if op=="b":
            width = 5
        elif op=="f":
            width = widths[args[0]]
        else:
            width = widths[args[0]]+widths[args[1]]
        if op=="h" and widths[args[0]]==45:
            for branch,mode in zip(("H","V"),args[3:5],strict=True):
                if mode=="flat":
                    result.append({"node":i,"branch":branch,"book_sha256":family})
        widths.append(width)
    need(len(result)==44 and len({r["node"] for r in result})==30, "frozen direct consumer count")
    return result


def audit_consumers(rect,entries):
    need(entries==expected_consumers(rect),
         "frozen same-side identity: each direct key-9 flat consumer must select the same physical family book")


def compile_family(arch,family,rect,rules,routes):
    audit_consumers(rect,routes)
    model = arch["Native"](family,rect,rules,True)
    j,q = family.new[9]
    for route in routes:
        ports = model.nodes[model.raw[route["node"]]].ports
        horizontal = route["branch"]=="H"
        far = ports["N"].args[1 if horizontal else 2].args[0]
        hit = ports["A" if horizontal else "D"].args[1].args[0]
        need(model.f is family and model.edited and
             (far.kind,far.args,far.mass)==("flat",(9,True),q) and
             (hit.kind,hit.args,hit.mass)==("flat",(9,False),j-q),
             "compiled key-9 branch must use the admitted physical book and its two phase parts")
    return model


def create_member(family, model):
    out = read(WORK/"membership-05.json")
    forced = family.lift(family.word(family.new_context(),family.insertions[137]))+(972,37)
    need(out["blocks"][2]["token"]==45, "fixture target location")
    for j,block in enumerate(out["blocks"]):
        expr = model.tokens[block["token"]][2]
        word = forced if j==2 else tuple(block["packed"])
        path = model.locate(expr,word)
        # A retained singleton fixture path may enter another removed family word.
        if path is None and j!=2:
            word = model.sample(expr)
            path = model.locate(expr,word)
        need(path is not None,f"family fixture slot {j}")
        block["packed"],block["path"] = list(word),path
    out["word"] = "".join(str(d) for b in out["blocks"] for x in b["packed"]
                          for d in family.arch["digits"](x))
    verify_member(family,model,out)
    return out


def verify_member(family,model,fixture):
    model.verify_fixture(fixture)
    word = family.lift(family.word(family.new_context(),family.insertions[137]))+(972,37)
    need(fixture["blocks"][2]["token"]==45 and tuple(fixture["blocks"][2]["packed"])==word,
         "family fixture must exhibit a new context in port 45")


def rejection(label,needle,fn):
    try:
        fn()
    except ValueError as exc:
        need(needle in str(exc),f"{label} rejected for unexpected reason: {exc}")
        print(f"REJECT [{label}]: {exc}")
        return
    raise ValueError(f"corruption accepted: {label}")


def corruptions(family,model,rect,rules,certificate,arch):
    edits = read(CORRUPTIONS)
    deletions = dict(family.deletions)
    bad = edits["incorrect_blocker"]
    deletions[bad["row"]] = tuple(bad["packed_pair"])
    rejection("incorrect blocker","incorrect blocker",lambda: family.audit(deletions))
    for label in ("even_context","all_neutral_context"):
        c = tuple(edits[label])
        phases = tuple(map(family.state,c))
        need(all(x in f for x,f in zip(c,family.context_factors,strict=True)),
             "guard corruption must be in stationary factors")
        if label=="even_context":
            need(set(phases)=={1,2} and phases.count(2)%2==0,"even corruption must test parity")
        else:
            need(phases==(1,)*len(c),"all-neutral corruption must hit only neutral flags")
        rejection(label,"fails odd one-flag guard",lambda: family.admitted_context(c))
    routes = copy.deepcopy(certificate["consumers"])
    missing = edits["missing_flat_consumer"]
    i = next(i for i,r in enumerate(routes) if (r["node"],r["branch"])==(missing["node"],missing["branch"]))
    routes[i]["book_sha256"] = edits["missing_flat_consumer"]["wrong_book"]
    rejection("missing flat consumer","frozen same-side identity",
              lambda: compile_family(arch,family,rect,rules,routes))
    invalid = copy.deepcopy(rect)
    c = edits["terminal_separation"]
    tail = invalid["templates"][invalid["parents"][c["parent"]][7]]
    tail[c["overwrite_tail_index"]] = tail[c["copy_tail_index"]]
    rejection("invalid terminal separation","failed terminal separation within parent",
              lambda: arch["Native"](family,invalid,rules,True).verified_mass())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-artifacts",action="store_true")
    args = parser.parse_args()
    pins()
    arch = runpy.run_path(str(WORK/"native-05.py"))
    arch["pins"]()
    spec = read(FAMILY_SPEC)
    review = read(ROOT/"data/independent-incidence.json")
    scalar = read(ROOT/"data/singleton-comparison.json")
    poly = read(WORK/"polynomial-06.json")
    original = arch["Foundation"]()
    family = Family(original,arch,spec,review)
    rect = arch["uncompress"](ROOT/"benchmark/upstream/data/rectangles.json.gz")
    rules = read(ROOT/"benchmark/upstream/data/rules.json")
    arch["check_rules"](rules)
    old_model = arch["Native"](original,rect,rules,False)
    singleton_model = arch["Native"](original,rect,rules,True)
    routes = expected_consumers(rect) if args.write_artifacts else read(CERTIFICATE)["consumers"]
    model = compile_family(arch,family,rect,rules,routes)
    old,old_cover = old_model.verified_mass()
    singleton,single_cover = singleton_model.verified_mass()
    mass,cover = model.verified_mass()
    need(cover==old_cover==single_cover, "matched terminal pair coverage")
    need(old==int(original.source["M"]) and singleton==int(scalar["M"]),
         "exact LaV and verified singleton comparison")
    need(old<singleton<mass and mass==int(review["exact_new_M"]),"exact native mass improvement")
    need(mass-singleton==int(review["exact_delta_from_singleton"]),"exact singleton delta")
    coeff = list(map(int,poly["coefficients_low_to_high"]))
    def eval_poly(t):
        result = 0
        for c in reversed(coeff):
            result = result*t+c
        return result
    need([eval_poly(t) for t in (0,1,family.odd)]==[old,singleton,mass],
         "native counting agrees with frozen polynomial")
    # Independently evaluate each token polynomial at the proposed family size.
    for (_,_,e),pcoeff in zip(model.tokens,poly["terminal_port_coefficients_low_to_high"],strict=True):
        c = list(map(int,pcoeff))
        need(e.mass==sum(a*family.odd**i for i,a in enumerate(c)), "token count polynomial")
    floor = review["strict_root_floor_integer"]
    scaled = mass * 10**21000
    need(floor**700 < scaled < (floor+1)**700,"strict family root enclosure")
    for control_mass,control_root in ((old,original.source["root"]),(singleton,scalar["root"])):
        lo = int(control_root.replace(".",""))
        need(lo**700 < control_mass*10**21000 < (lo+1)**700,"strict control root enclosure")
    digits = str(floor)
    upper_digits = str(floor+1)
    endpoint = digits[0]+"."+digits[1:]
    upper = upper_digits[0]+"."+upper_digits[1:]

    computed = {
        "dimension":700,"family_spec_sha256":digest(FAMILY_SPEC),"consumers":expected_consumers(rect),
        "incidence":family.incidence,"odd_contexts":family.odd,"excluded_even_contexts":family.even,
        "side_counts":{"old":original.old[9],"singleton":original.new[9],"family":family.new[9]},
        "rectangle_pair_coverage":{"rectangles":cover[0],"prefix":cover[1],"tail":cover[2]},
        "mass_lav":str(old),"mass_singleton":str(singleton),"mass_family":str(mass),
        "delta_lav":str(mass-old),"delta_singleton":str(mass-singleton),
        "strict_root_interval":[endpoint,upper],
    }
    if args.write_artifacts:
        write(CERTIFICATE,computed)
        write(MEMBER,create_member(family,model))
    certificate = read(CERTIFICATE)
    audit_consumers(rect,certificate["consumers"])
    # Round-trip tuple-valued counts faithfully before comparing stored claims.
    need(certificate==json.loads(json.dumps(computed)), "stored certificate disagrees with native count")
    fixture = read(MEMBER)
    verify_member(family,model,fixture)
    new_port = tuple(fixture["blocks"][2]["packed"])
    need(singleton_model.locate(singleton_model.tokens[45][2],new_port) is None,
         "exhibited port member already in singleton port")
    corruptions(family,model,rect,rules,certificate,arch)
    print("PASS native membership: 700 residues, ten paths, new at token 45")
    print("PASS consumers: 44 identical family routes across 30 raw nodes")
    print("PASS identical terminal coverage for all three models:",cover)
    print("M_LaV =",old)
    print("M_singleton =",singleton)
    print("M_family =",mass)
    print("M_family - M_singleton =",mass-singleton)
    print("Strict 700th-root interval:",endpoint,upper)
    print("Peak RSS bytes on macOS:",getrusage(RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    try:
        main()
    except (ValueError,AssertionError) as exc:
        print(f"REJECT: {exc}",file=sys.stderr)
        sys.exit(1)
