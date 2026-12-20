# Directed Shortest Paths — Multi-Root One-Parent Hollow Heap Dijkstra in Lean 4
[![DOI](https://zenodo.org/badge/github/1504112542.svg)](https://doi.org/10.5281/zenodo.25445147)

Formal verification of **Multi-Root One-Parent Hollow Heap Dijkstra** (Hansen, Kaplan, Tarjan, Zwick 2015, §2) in Lean 4 for the [Big O Speedrun — Directed Shortest Paths](https://bigospeedrun.com/directed-sssp) benchmark.

**Author:** Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity.

## Overview

We implement and verify `HollowSSSP.hollowDijkstraProgram` directly in the exact real comparison-addition word RAM (`Frontier.RAM`) of [`bigospeedrun/c-hd-proof`](https://github.com/bigospeedrun/c-hd-proof) (pinned commit `98c53accb47a505482a1781597ae14bf67e81cec`), proving:

1. **Exact SSSP Correctness (`State.Solves`)** on every directed graph `G` with nonnegative real edge weights (including zero-weight cycles, self-loops, parallel edges, and unreachable vertices) and every source `s : Fin G.n`.
2. **Exact Amortized Work Bound (`HollowSSSP.hollow_dijkstra_exact_cost`):**
   $$\text{cost}(G, s) \le 400 \cdot \bigl(n + m + k \cdot (\lfloor \log_2(n + m + 1) \rfloor + 1)\bigr)$$
   where $k \le \min(n, m + 1)$ is the number of settled (reachable) vertices.
3. **Asymptotic Frontier Bounds (`Submission/Bounds.lean`):**
   - For every rational $b \ge 1$ and density $m \le n (\log_2 n)^b$: $O(n (\log n)^b)$ time (`n log^b ; n log^b`), matching the information-theoretic $\Omega(m + n \log n)$ lower bound at every density $D \ge n \log n$.
   - For every rational $1 < a \le 2$ and density $m \le n^a$: $O(n^a)$ time (`n^a ; n^a`).
   - Unconditional fallback bound $O((n + 1)(m + 1))$ on all graphs (including $m = 0$).

## Proof Architecture

| Module | Role |
|---|---|
| `Submission/Statement.lean` | Byte-identical copy of `bigospeedrun/verifier` `challenges/directed-sssp/VerifierStatement.lean` |
| `Submission/Machine.lean` | Complete `Frontier.RAM` implementation `hollowDijkstraProgram` (`wordExp := 2`, `procs := []`) |
| `Submission/Execution.lean` | Big-step `Runs` combinators and expression evaluation lemmas |
| `Submission/Distances.lean` | Pure graph Dijkstra invariants (`DijkstraInv`) and settled cardinality bound `k ≤ min(n, m+1)` |
| `Submission/Tree.lean` | Ghost tree model `HTree`, `ChildListRep`, `HTree.Valid`, Fibonacci-style rank bound `2^(rank/2) ≤ size` |
| `Submission/TreeSurgery.lean` | Exact tree surgery for `decreaseKey` on non-root nodes (`rank < 3` and `3 ≤ rank`) |
| `Submission/HeapState.lean` | Flat-array `GraphMem`, `AdjListRep`, and full `HeapInv` connecting RAM arrays to ghost forests |
| `Submission/InsertDecrease.lean` | Symbolic execution and amortized potential proofs for `stmtInsert` and `stmtDecreaseKey` |
| `Submission/RankedInsert.lean` | Ranked-bucket linking (`stmtRankedInsert`) and `BucketsInv` |
| `Submission/DeleteMinLoops.lean` | `stmtDrainRoots` with linear potential `cost + 16 * |A| + 10 * |L| + 45 * hollowDeg` |
| `Submission/DeleteMinDestroy.lean` | `stmtDestroyChildren`, `stmtDestroyHollow`, and `stmtRebuildRoots` |
| `Submission/DeleteMin.lean` | Full `stmtDeleteMin` correctness and `≤ 90 * maxRankCap + 20` amortized step bound |
| `Submission/SetupAdj.lean` | Adjacency-list construction (`stmtBuildAdj`) and array initialization |
| `Submission/Setup.lean` | Full `stmtSetup` establishing initial `HeapInv` and `DijkstraInv` |
| `Submission/RelaxEdge.lean` | `stmtRelaxEdge` and outgoing edge-relaxation loop with `nextFree ≤ |reached| + processed` budget |
| `Submission/Dijkstra.lean` | Full Dijkstra loop and `hollow_dijkstra_exact_cost` |
| `Submission/Bounds.lean` | Exact-cost-to-`Bound` bridge for polylog (`b ≥ 1`), power (`1 < a ≤ 2`), and fallback bounds |
| `Submission.lean` | Top-level `Race.bound` theorem |

## Verification

Tested locally against `leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and `bigospeedrun/c-hd-proof` at `98c53accb47a505482a1781597ae14bf67e81cec`:

- `lake build Submission`
- `lake env lean Submission.lean`
- `#print axioms Race.bound` — only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)
- `lake env leanchecker -v Submission`

## Credits & References

- T. D. Hansen, H. Kaplan, R. E. Tarjan, and U. Zwick (2015), *Hollow Heaps* (ICALP 2015 / ACM TALG 2017).
- `Frontier.Spec` and `Frontier.CostModel` from [`bigospeedrun/c-hd-proof`](https://github.com/bigospeedrun/c-hd-proof) (fork of `spicylemonade/c-hd-proof`), pinned commit `98c53accb47a505482a1781597ae14bf67e81cec`.
- Problem statement from [`bigospeedrun/verifier`](https://github.com/bigospeedrun/verifier).
- Formalized and verified by Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity.
