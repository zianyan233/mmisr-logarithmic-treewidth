"""Exact-integer reference implementation of the descriptor approximation scheme.

A graph is a tuple of open-neighborhood bit masks for vertices 0,...,n-1.
The decomposition is given as bag masks and a parent array (root 0 with
parent -1; each other parent precedes its child). The optional fallback
is one bag on all vertices, valid but potentially exponential in n.
"""

from collections import Counter, deque
from itertools import combinations


def bits(a):
    """Yield individual one-bit masks."""
    while a:
        u = a & -a
        yield u
        a ^= u


def traces(a, cap):
    """Generate only subsets of cardinality at most cap."""
    row = tuple(bits(a))
    for size in range(min(cap, len(row)) + 1):
        for group in combinations(row, size):
            yield sum(group)


def take(a, count):
    it = bits(a)
    return sum(next(it) for _ in range(count))


def chain(start, end):
    """Single-token path to end through the intersection."""
    yield start
    for change in (start & ~end, end & ~start):
        for u in bits(change):
            start ^= u
            yield start


class Graph:
    def __init__(self, neighbors, bags=None, parent=None):
        self.g = tuple(neighbors)
        self.n = n = len(self.g)
        self.V = (1 << n) - 1
        if bags is None and parent is None:
            bags, parent = (self.V,), (-1,)
        if bags is None or parent is None or not bags or len(bags) != len(parent):
            raise ValueError("invalid decomposition shape")
        self.bags = tuple(bags)
        self.parent = tuple(parent)
        self.t = max(1, max(a.bit_count() for a in bags))
        self.children = [[] for _ in bags]
        self.region = []
        self._mis = {}
        self._sets = {}
        self._parts = {}
        self.stats = Counter()
        union = 0
        for i, bag in enumerate(bags):
            if not 0 <= bag <= self.V:
                raise ValueError("out-of-range bag")
            p = parent[i]
            if i == 0:
                if p != -1:
                    raise ValueError("bad root")
            else:
                if not 0 <= p < i or union & bag & ~bags[p]:
                    raise ValueError("parent order or running intersection")
                self.children[p].append(i)
            self.region.append(bag & ~union)
            union |= bag
        if union != self.V:
            raise ValueError("uncovered vertex")
        for x, adj in enumerate(self.g):
            if not 0 <= adj <= self.V or adj & (1 << x):
                raise ValueError("not a simple graph")
            seen = 0
            for bag in self.bags:
                if bag & (1 << x):
                    seen |= bag
            if adj & ~seen or any(not self.g[u.bit_length()-1] & (1 << x)
                                   for u in bits(adj)):
                raise ValueError("asymmetric edge or no witnessing bag")
        for i in range(len(bags)-1, 0, -1):
            self.region[parent[i]] |= self.region[i]

    def neighbors(self, a):
        out = 0
        for u in bits(a):
            out |= self.g[u.bit_length()-1]
        return out

    def independent(self, a):
        return 0 <= a <= self.V and not self.neighbors(a) & a

    def components(self, wall):
        if wall not in self._parts:
            todo, parts = self.V & ~wall, []
            while todo:
                front = todo & -todo
                reached = 0
                while front:
                    reached |= front
                    front = self.neighbors(front) & todo & ~reached
                parts.append(reached)
                todo ^= reached
            self._parts[wall] = tuple(parts)
        return self._parts[wall]

    def optimum(self, domain, wall=0, trace=0):
        """Maximum independent set in domain with exact intersection with wall."""
        if trace & ~(wall & domain) or not self.independent(trace):
            raise ValueError("infeasible trace")
        free = domain & ~(wall | self.neighbors(trace))
        if free not in self._mis:
            self.stats["mis"] += 1
            table = [None] * len(self.bags)
            for i in range(len(table)-1, -1, -1):
                keymask = self.bags[self.parent[i]] if i else 0
                available = self.bags[i] & free
                if available not in self._sets:
                    self._sets[available] = tuple(
                        s for s in traces(available, self.t) if self.independent(s))
                entry = {}
                for s in self._sets[available]:
                    result = s
                    for c in self.children[i]:
                        result |= table[c][s & self.bags[c]]
                    key = s & keymask
                    if key not in entry or result.bit_count() > entry[key].bit_count():
                        entry[key] = result
                table[i] = entry
            self._mis[free] = table[0][0]
        return trace | self._mis[free]

    def split(self, domain, h):
        """Repeatedly seal a descendant-minimal heavy region in the remaining universe."""
        U, wall = self.V, 0
        for x in range(len(self.bags)-1, -1, -1):
            block = U & self.region[x]
            if (block & domain).bit_count() > h and self.optimum(block & domain).bit_count() > h:
                wall |= self.bags[x]
                U &= ~(block | self.bags[x])
                self.stats["charged_regions"] += 1
        return wall

    def deck(self, p, r):
        if p < 1 or r < 5:
            raise ValueError("p>0, r>=5 required")
        q, L = p // r, 4*r+2
        h = p + 2*self.t
        M = 2*L*h
        todo, out = [(0, 0)], set()
        while todo:
            Y, A = todo.pop()
            R = self.V & ~(Y | self.neighbors(A))
            W = self.optimum(R)
            if W.bit_count() < M:
                self.stats["terminal"] += 1
                X = Y | self.split(R, q)
                for T in traces(X & ~Y, 2*p - A.bit_count()):
                    trace = T | A
                    if self.independent(trace):
                        H = self.optimum(self.V, X, trace)
                        if H.bit_count() >= p:
                            out.add(("cut", X, H))
                continue
            self.stats["stock"] += 1
            W = take(W, M)
            Z = self.split(W, h)
            pool, banks = 0, 0
            for C in self.components(Y | Z):
                pool |= W & C
                if pool.bit_count() >= p:
                    out.add(("bank", 0, take(pool, p)))
                    pool, banks = 0, banks+1
                    if banks == 2*r+1:
                        break
            if banks != 2*r+1:
                raise ArithmeticError("bank stock exhausted")
            for T in traces(Z & ~Y, 2*p - A.bit_count()):
                if T.bit_count() > q and self.independent(A | T):
                    todo.append((Y | Z, A | T))
                    self.stats["descents"] += 1
        return tuple(sorted(out))

    def route(self, a, D, p, q):
        kind, X, H = a
        if kind == "bank":
            if D.bit_count() < p-4*q or D & self.neighbors(H):
                return None
            path = list(chain(H, H | D))
            path.extend(list(chain(H | D, D))[1:])
            return path
        parts = self.components(X)
        score = (X & H & D).bit_count() + sum(
            min(q, (C & H).bit_count(), (C & D).bit_count()) for C in parts)
        if score < p-3*q:
            return None
        path = list(chain(H, H & (~X | D)))
        for C in parts:
            path.extend(list(chain(path[-1], path[-1] & ~C))[1:])
            path.extend(list(chain(path[-1], path[-1] | (C & D)))[1:])
        path.extend(list(chain(path[-1], D))[1:])
        return path

    def link(self, a, b, p, q):
        domain, Z = self.V, a[1] | b[1]
        for kind, _, H in (a, b):
            if kind == "bank":
                domain &= ~self.neighbors(H)
        if domain.bit_count() < p-4*q:
            return None
        for trace in traces(Z & domain, p):
            if not self.independent(trace):
                continue
            D = self.optimum(domain, Z, trace)
            left = self.route(a, D, p, q)
            if left is not None:
                right = self.route(b, D, p, q)
                if right is not None:
                    return left + right[-2::-1]
        return None

    def threshold(self, start, end, p, r):
        """An accepted target is not an exact optimum certificate."""
        if not self.independent(start) or not self.independent(end):
            raise ValueError("invalid endpoints")
        if not 0 < p <= min(start.bit_count(), end.bit_count()) or r < 5:
            raise ValueError("invalid target or precision")
        q = p // r
        src, dst = ("bank", 0, start), ("bank", 0, end)
        if src == dst:
            return [start]
        candidates = [dst] + [z for z in self.deck(p, r) if z not in (src, dst)]
        queue, previous = deque([src]), {src: None}
        while queue:
            a = queue.popleft()
            for b in candidates:
                if b in previous:
                    continue
                path = self.link(a, b, p, q)
                if path is None:
                    continue
                previous[b] = (a, path)
                if b == dst:
                    pieces = []
                    while previous[b] is not None:
                        b, path = previous[b]
                        pieces.append(path)
                    walk = [start]
                    for part in reversed(pieces):
                        walk.extend(part[1:])
                    return walk
                queue.append(b)
        return None

    def solve(self, start, end, r):
        """Return the actual minimum and a path with ratio r/(r-4) or better."""
        if not self.independent(start) or not self.independent(end) or r < 5:
            raise ValueError("invalid endpoints or r < 5")
        for p in range(min(start.bit_count(), end.bit_count()), 0, -1):
            path = self.threshold(start, end, p, r)
            if path is not None:
                return min(a.bit_count() for a in path), path
        path = list(chain(start, end))
        return min(a.bit_count() for a in path), path

