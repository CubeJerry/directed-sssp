import Submission.Statement
import Submission.Dijkstra

/-!
# Directed Shortest Paths — `n log ; n log` (Multi-Root One-Parent Hollow Heap Dijkstra)

Author: Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity.

Algorithm: Multi-root one-parent Hollow Heap Dijkstra (Hansen, Kaplan, Tarjan, Zwick 2015, §2)
implemented directly in the `Frontier.RAM` exact real cost model (`bigospeedrun/c-hd-proof`),
achieving exact shortest-path correctness and `O(n + m + k (log₂(n + m + 1) + 1))` RAM steps
with `k ≤ min(n, m + 1)` settled vertices.

In particular, on graphs with density `m ≤ n log₂ n` (`Sparse 1 1`), the algorithm runs in
`O(n log n)` RAM steps (`Time 1 1 0 n`), matching the information-theoretic `Ω(n log n)` bound
at density `D = n log n` (and unconditionally within `O((n + 1)(m + 1))` on all graphs).
-/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound
      ((1 : ℚ) / 1) ((1 : ℚ) / 1)
      ((1 : ℚ) / 1) ((1 : ℚ) / 1) ((0 : ℚ) / 1) := by
  simpa using HollowSSSP.bound_of_exact_cost
    HollowSSSP.hollow_dijkstra_exact_cost
    (HollowSSSP.polylog_density_bound 1 le_rfl)
