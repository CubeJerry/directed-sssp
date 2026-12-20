import Submission.Statement
import Submission.Dijkstra

/-!
# Directed Shortest Paths — `n log^4 ; n log^4` (Multi-Root One-Parent Hollow Heap Dijkstra)

Author: Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity.

Algorithm: Multi-root one-parent Hollow Heap Dijkstra (Hansen, Kaplan, Tarjan, Zwick 2015, §2)
implemented directly in the `Frontier.RAM` exact real cost model (`bigospeedrun/c-hd-proof`),
achieving exact shortest-path correctness and `O(n + m + k (log₂(n + m + 1) + 1))` RAM steps
with `k ≤ min(n, m + 1)` settled vertices.
-/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound
      ((1 : ℚ) / 1) ((4 : ℚ) / 1) ((1 : ℚ) / 1) ((4 : ℚ) / 1) ((0 : ℚ) / 1) := by
  simpa using HollowSSSP.bound_of_exact_cost
    HollowSSSP.hollow_dijkstra_exact_cost
    (HollowSSSP.polylog_density_bound 4 (by norm_num))
