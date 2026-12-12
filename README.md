# Reconfiguring Independent Sets at Logarithmic Treewidth

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136339.svg)](https://doi.org/10.5281/zenodo.25136339)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Research preprint, 12 December 2026

[Read the paper](paper/main.pdf) · [TeX](paper/main.tex) · [Formal guarantee](lean/MMScheme.lean) · [Reference solver](verification/solver.py)

How many tokens can be kept on the graph throughout a reconfiguration? One token may be removed or added at a time, and the occupied vertices must remain independent. The value is the smallest number of tokens present, including the endpoints.

For an integer **r ≥ 5** and graph of treewidth **k**, the algorithm constructs a path of value at least **(1 − 4/r) OPT** in deterministic time **2^O(r²(k+1)) n^O(1)**. Take r = 4(⌈1/ε⌉ + 1) for a (1+ε)-approximation.

- **PTAS** for k = O(log n).
- **EPTAS** for any effectively sublogarithmic width bound, for example k = O(√log n) or k = O(log n / log log n).
- Not an EPTAS claim at k = Θ(log n), a polynomial-time algorithm for exact reachability, or a general-graph approximation guarantee in polynomial time.

This addresses the superconstant-treewidth question in [Hoang, Ohsaka, Saito and Tamura, ICALP 2026, article 108](https://doi.org/10.4230/LIPIcs.ICALP.2026.108), §1.1, p. 108:5. The authors' Theorem 3.4 gives an FPT approximation scheme with general computable dependence on k and ε. See also their [full version](https://arxiv.org/abs/2604.26714), Theorem 5.7.

## How the search works

For a target p and q = ⌊p/r⌋, the search builds a short list of representatives without knowing an optimal path. A representative is either a maximum independent set with a prescribed separator trace, or a bank of spare vertices. If no bank covers an unknown step, a compatible branch gains at least q+1 occupied wall vertices. This bounds the depth independently of n.

For a pair of representatives, an exact trace on the union of their walls determines an optimization problem. Every maximizing completion at a successful trace suffices: replacing one component while keeping the trace unchanged proves the necessary local bounds. The resulting paths can be expanded to individual token edits.

An accepted p is **not** necessarily attainable. The algorithm accepts every attainable p and returns a path of value at least p−4q on acceptance. It reports the minimum on the actual path.

## Reproduce

Requirements: Lean/Elan and Mathlib v4.33.1 (pinned), Python 3.10+ standard library, Bash and GNU coreutils. Run at the repository root:

```sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get)
bash verification/check.sh
```

The replay script builds the Lean target, checks all 64 axiom reports and compares five exact test outputs byte for byte. Do not use Python's optimized mode. A clean local build and a second independent build both passed on Lean 4.33.1. The stored [build transcript](verification/lean-build.log) includes machine-dependent timings; [normalized reports](verification/probes.txt) do not.

### Formal boundary

The Lean development proves the finite mathematical construction, including its trace and list cardinality bounds. It uses a rooted-tree decomposition and an arbitrary **correct** maximum-completion operator; [existence is proved by finite maximization](lean/MMOpt.lean). It does not postulate a path oracle. The encoding of TAR permits a step between nested sets, equivalent to single insertions/deletions as in the source, §2, footnote 4.

| Mathematical ingredient | Main Lean modules |
| --- | --- |
| Rooted decomposition, capacity separator and partition | MMRooted, MMSplit, MMComponents |
| Independent-set exchanges and component routes | MMBase, MMOpt, MMRoute |
| Reservoirs and adaptive covering | MMGroups, MMBanks, MMBuild |
| Relay links and transfer of an arbitrary path | MMDesc, MMLift |
| Trace, list and pair bounds; approximation guarantee | MMCount, MMSize, MMScheme |
| Axiom readout | MMChecks |

Lean's unfiltered terminal list may keep representatives smaller than p. They cannot cover a required set (see `MaxMin.Desc.Covers.eligible`); the Python implementation omits them. Single-edit expansion, efficient dynamic programming, the preprocessing theorem and asymptotic analysis are justified in the paper, not claimed as machine-checked implementations. No custom axioms, admitted proofs or native decision certificates are used.

### Reference solver

`verification/solver.py` accepts bit masks of open neighborhoods, bags and a parent array (root numbered zero, each other parent earlier than its child). Its one-bag fallback is valid but potentially exponential in n: the solver itself does not implement the treewidth preprocessing of [Bodlaender et al.](https://arxiv.org/abs/1304.6321).

```python
# Run from verification/. Graph = one edge and an isolated vertex.
from solver import Graph
G = Graph([2, 1, 0], bags=[3, 4], parent=[-1, 0])
value, path = G.solve(start=5, end=6, r=8)
assert value == 1 and (path[0], path[-1]) == (5, 6)
```

| Check | Scope |
| --- | --- |
| [exhaustive](verification/exhaustive.py) | Literal TAR state-graph comparison: all 76 labelled graphs through four vertices, 152 layouts, 10,360 ordered solves. Additional positive-slack and bank cases. |
| [adaptive_exact](verification/adaptive_exact.py) | 3,818,112 capacity checks; selected large-branch slices with 57 descents and 403,086 individual edits, not whole-list solves. |
| [relay_exact](verification/relay_exact.py) | 512,908 component-exchange checks including tied maximizers, plus negative controls and tight prescribed routes. |
| [require_cut](verification/require_cut.py) | Two full threshold runs forcing descent: no bank directly connects to the start, yet 57 cut descriptors are constructed. |
| [sharp_exact](verification/sharp_exact.py) | Three full solver runs attain the analysis guarantee for this implementation. The q=2 case checks two prescribed links, not the whole search. No lower bound on other algorithms is inferred. |

The finite tests are regressions; they do not prove the asymptotic result. The [source and scope note](SCOPE.md) records the comparison with prior work.

AI tools assisted in mathematical exploration, drafting, implementation, formalization and review. This is a research preprint and accompanying verification package, not a peer-reviewed publication.

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
