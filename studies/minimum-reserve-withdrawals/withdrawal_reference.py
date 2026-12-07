"""Independent native menu referee and original withdrawal controls."""

from functools import lru_cache
from itertools import combinations, product


def native_accepts(route, query):
    return all(a != b for a,b in zip(route["labels"],query,strict=True))


def replay(routes, menu, withdrawn=()):
    originals = {row["id"]:row for row in routes if row["id"] not in withdrawn}
    accepted = set()
    for step in menu:
        query = step["query"]
        assert len(query)==3
        fresh = {name for name,row in originals.items() if name not in accepted and native_accepts(row,query)}
        assert step["witness"] in fresh
        accepted.update(fresh)


class NativeMenus:
    """Search literal rejection-set successors. Uses no six-cell structure."""

    def __init__(self, routes):
        self.routes = tuple(routes)
        self.index = {r["id"]:i for i,r in enumerate(routes)}
        assert len(self.index)==len(routes)
        full = (1 << len(routes))-1
        self.full = full
        groups = [dict() for _ in range(3)]
        for i,route in enumerate(routes):
            assert len(route["labels"])==3
            for axis,label in enumerate(route["labels"]):
                groups[axis][label] = groups[axis].get(label,0)|(1<<i)
        for pool in groups:
            fresh = "fresh"
            while fresh in pool:
                fresh += "-"
            pool[fresh] = 0
        representatives = {}
        for (a,x),(b,y),(c,z) in product(*(group.items() for group in groups)):
            reject = x|y|z
            if reject != full:
                representatives.setdefault(reject,(a,b,c))
        self.rejections = sorted(representatives.items(),key=lambda row: -row[0].bit_count())

    def find(self, target=8, withdrawn=()):
        remove = sum(1<<self.index[name] for name in set(withdrawn))
        @lru_cache(maxsize=None)
        def locate(remaining, need):
            if need==0:
                return ()
            if remaining.bit_count()<need:
                return None
            considered = set()
            for mask,query in self.rejections:
                rejected = remaining & mask
                new = remaining ^ rejected
                if not new or rejected.bit_count()<need-1 or rejected in considered:
                    continue
                considered.add(rejected)
                following = locate(rejected,need-1)
                if following is not None:
                    witness = self.routes[(new & -new).bit_length()-1]["id"]
                    return ({"query":query,"witness":witness},*following)
            return None
        result = locate(self.full ^ remove,target)
        if result is not None:
            replay(self.routes,result,withdrawn)
        return result


def exact_vertex_cover(vertices, edges):
    for count in range(vertices+1):
        for found in combinations(range(vertices),count):
            if all(a in found or b in found for a,b in edges):
                return found
    raise AssertionError("No complete vertex cover")


def vertex_catalogue(vertices, edges):
    """The publicly specified reduction with independent original names."""
    rows = []
    def insert(name,a,b,c):
        rows.append({"id":name,"labels":[a,b,c]})
    for v in range(vertices):
        insert(f"v-{v}",f"R{v}",f"C{v}",f"Z{v}")
        for copy in range(vertices+1):
            label = f"G{v}-{copy}"
            insert(label,f"R{v}",f"c{label}",f"s{label}")
    for e,(a,b) in enumerate(edges):
        insert(f"e-{e}-B",f"R{a}",f"J{e}",f"T{e}")
        insert(f"e-{e}-D",f"I{e}",f"C{b}",f"T{e}")
        insert(f"e-{e}-E",f"R{b}",f"J{e}",f"S{e}")
        insert(f"e-{e}-F",f"I{e}",f"C{a}",f"S{e}")
    for copy in range(vertices+1):
        insert(f"isolated-{copy}",f"rY{copy}",f"cY{copy}",f"sY{copy}")
    return rows


def native_optimum(menu_oracle, maximum):
    tested = 0
    names = [r["id"] for r in menu_oracle.routes]
    for count in range(maximum+1):
        for remove in combinations(names,count):
            tested += 1
            if menu_oracle.find(withdrawn=remove) is None:
                return {"optimum":count,"withdraw":remove,"tested":tested}
    return None
