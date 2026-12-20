import Submission.Setup
import Submission.DeleteMin
import Submission.RelaxEdge
import Submission.Bounds

/-!
# Multi-Root One-Parent Hollow Heap Dijkstra — Full Correctness and Exact Cost

This module proves:
- `run_dijkstraStep`: one iteration of `Code.stmtDijkstraStep` (`deleteMin`, settle `u_min`,
  relax all outgoing edges of `u_min`), preserving `GraphMem`, `HeapInv`, `DijkstraInv`,
  the `nextFree` allocation budget, and charging `≤ 90 * maxRankCap + 200 * deg(u) + 35`
  amortized RAM steps.
- `run_mainLoop`: full execution of the priority-queue loop `while minIdx < NONE do stmtDijkstraStep`
  by induction on `G.n - |closed|`.
- `hollow_dijkstra_exact_cost`: for every graph `G` and source `s : Fin G.n`,
  `hollowDijkstraProgram` terminates in exact real semantics, outputs exact shortest-path
  distances (`r.Solves G s`), and runs within `400 * hollowWorkBudget G.n G.m k` steps for
  a settled vertex count `k ≤ G.n` and `k ≤ G.m + 1`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped ENNReal NNReal BigOperators

/-! ### Closed vertex finset and processed outgoing edge accounting -/

/-- Decidable finset of currently settled vertices. -/
def closedSet (G : Graph) (st : Memory) : Finset (Fin G.n) :=
  Finset.univ.filter (fun v : Fin G.n => st.wa "settled" v.val ≠ 0)

theorem mem_closedSet_iff {G : Graph} {st : Memory} {v : Fin G.n} :
    v ∈ closedSet G st ↔ v ∈ memClosed G st := by
  simp [closedSet, memClosed]

/-- Total number of outgoing edges across a finset of vertices `S`. -/
def outEdgesSum (G : Graph) (S : Finset (Fin G.n)) : ℕ :=
  ∑ u ∈ S, (outEdges G u).length

theorem outEdges_length_eq_card (G : Graph) (u : Fin G.n) :
    (outEdges G u).length = (Finset.univ.filter (fun e : Fin G.m => G.src e = u)).card := by
  rw [← List.toFinset_card_of_nodup (nodup_outEdges G u)]
  congr 1
  ext e
  simp [mem_outEdges]

theorem outEdgesSum_le_m (G : Graph) (S : Finset (Fin G.n)) :
    outEdgesSum G S ≤ G.m := by
  unfold outEdgesSum
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin G.n))
      (fun u => Finset.univ.filter (fun e : Fin G.m => G.src e = u)) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact hne (he₁.symm.trans he₂)
  have hcard : (S.biUnion (fun u => Finset.univ.filter (fun e : Fin G.m => G.src e = u))).card =
      ∑ u ∈ S, (outEdges G u).length := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => (outEdges_length_eq_card G u).symm
  rw [← hcard]
  simpa using Finset.card_le_univ
    (S.biUnion (fun u => Finset.univ.filter (fun e : Fin G.m => G.src e = u)))

theorem outEdgesSum_insert {G : Graph} {S : Finset (Fin G.n)} {u : Fin G.n} (hu : u ∉ S) :
    outEdgesSum G (insert u S) = outEdgesSum G S + (outEdges G u).length := by
  unfold outEdgesSum
  rw [Finset.sum_insert hu, Nat.add_comm]

theorem outEdgesSum_empty (G : Graph) : outEdgesSum G ∅ = 0 := by
  simp [outEdgesSum]

theorem closedSet_eq_empty_of_memClosed {G : Graph} {st : Memory} (h : memClosed G st = ∅) :
    closedSet G st = ∅ := by
  ext v
  simp [mem_closedSet_iff, h]

theorem closedSet_storeW_settled {G : Graph} {st : Memory} {u : Fin G.n} :
    closedSet G (st.storeW "settled" u.val 1) = insert u (closedSet G st) := by
  ext v
  simp only [closedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    State.storeW, ite_true]
  by_cases hvu : v = u
  · subst hvu; simp
  · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
    simp [hvu, hne]

theorem memClosed_storeW_settled {G : Graph} {st : Memory} {u : Fin G.n} :
    memClosed G (st.storeW "settled" u.val 1) = insert u (memClosed G st) := by
  ext v
  simp only [memClosed, Set.mem_setOf_eq, Set.mem_insert_iff, State.storeW, ite_true]
  by_cases hvu : v = u
  · subst hvu; simp
  · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
    simp [hvu, hne]

theorem memLabels_congr {G : Graph} {s t : Memory}
    (hr : ∀ i, t.wa "reach" i = s.wa "reach" i)
    (hd : ∀ i, t.va "dist" i = s.va "dist" i) :
    memLabels G t = memLabels G s := by
  funext v
  simp [memLabels, State.label, hr, hd]

theorem memClosed_congr {G : Graph} {s t : Memory}
    (hs : ∀ i, t.wa "settled" i = s.wa "settled" i) :
    memClosed G t = memClosed G s := by
  ext v
  simp [memClosed, hs]

theorem closedSet_congr {G : Graph} {s t : Memory}
    (hs : ∀ i, t.wa "settled" i = s.wa "settled" i) :
    closedSet G t = closedSet G s := by
  ext v
  simp [closedSet, hs]

/-! ### Single Dijkstra Iteration (`Code.stmtDijkstraStep`) -/

theorem run_dijkstraStep {G : Graph} {s : Fin G.n} {st : Memory} {F : List HTree}
    (gm : GraphMem G st)
    (hi : HeapInv G st F)
    (hdijk : DijkstraInv s (memClosed G st) (memLabels G st))
    (hreach : ∀ v ∈ closedSet G st, G.Reachable s v)
    (hnf : st.w "nextFree" ≤ (reachedSet G st).card + outEdgesSum G (closedSet G st))
    (hne : st.w "minIdx" ≠ st.w "NONE") :
    ∃ (st' : Memory) (F' : List HTree) (u : Fin G.n),
      Runs stmtDijkstraStep st st' ∧
      GraphMem G st' ∧
      HeapInv G st' F' ∧
      DijkstraInv s (memClosed G st') (memLabels G st') ∧
      u ∉ closedSet G st ∧
      closedSet G st' = insert u (closedSet G st) ∧
      (∀ v ∈ closedSet G st', G.Reachable s v) ∧
      st'.w "nextFree" ≤ (reachedSet G st').card + outEdgesSum G (closedSet G st') ∧
      st'.cost + 45 * (F'.length + forestHollowDeg st' F') ≤
        st.cost + 45 * (F.length + forestHollowDeg st F) +
          90 * st.w "maxRankCap" + 200 * (outEdges G u).length + 35 ∧
      (∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE"] : List String),
        st'.w r = st.w r) := by
  -- 1. Extract global minimum `u` via `run_deleteMin`
  obtain ⟨s1, F1, u, hdm_run, hs1_gm, hs1_umin, hel_u, hglobal_min, hs1_hi_set, hs1_nf,
    hs1_cost, hs1_rs, hs1_va, hs1_w⟩ := run_deleteMin gm hi hne
  have hu_not_closed : u ∉ closedSet G st := by
    simp [closedSet, hel_u.2]
  have hu_pending : Pending (memClosed G st) (memLabels G st) u :=
    eligible_iff_pending.mp hel_u
  have hmin_pending : ∀ v : Fin G.n, Pending (memClosed G st) (memLabels G st) v →
      memLabels G st u ≤ memLabels G st v := by
    intro v hv
    have hel_v : Eligible G st v := eligible_iff_pending.mpr hv
    simp only [memLabels, State.label, hel_u.1, hel_v.1, ite_false]
    exact ENNReal.coe_le_coe.mpr (hglobal_min v hel_v)
  have hu_exact : memLabels G st u = G.dist s u :=
    hdijk.exact_min hu_pending hmin_pending
  have hu_reach : G.Reachable s u :=
    Graph.dist_ne_top_iff.mp (hu_exact ▸ hu_pending.2)
  -- 2. Execute `settled[u_min] := 1`, `du := dist[u_min]`, `e := head[u_min]`
  have hs1_cap := hs1_gm.cap_bounds
  have hc1 : 1 < s1.cap := by omega
  let s2 := (s1.storeW "settled" u.val 1).charge 1
  let s3 := (s2.setV "du" (s1.va "dist" u.val)).charge 1
  let s4 := (s3.setW "e" (s1.wa "head" u.val)).charge 1
  have hs2 : Runs (Stmt.wstore "settled" (wv "u_min") (wl 1)) s1 s2 :=
    Runs.wstore (by simp [wv, hs1_umin]) (evalW_lit hc1) (by rw [hs1_gm.len_settled]; exact u.isLt)
  have hs3 : Runs (Stmt.vset "du" (vld "dist" (wv "u_min"))) s2 s3 :=
    Runs.vset (by
      have hld := evalV_load (s := s2) (arr := "dist") (evalW_var s2 "u_min")
        (by show s2.w "u_min" < s1.vlen "dist"
            simp [s2, State.charge, State.storeW, hs1_umin, hs1_gm.len_dist, u.isLt])
      simpa [vld, wv, s2, State.charge, State.storeW, hs1_umin] using hld)
  have hs4 : Runs (Stmt.wset "e" (wld "head" (wv "u_min"))) s3 s4 :=
    Runs.wset (by
      have hld := evalW_load (s := s3) (arr := "head") (evalW_var s3 "u_min")
        (by show s3.w "u_min" < s1.wlen "head"
            simp [s3, s2, State.charge, State.setV, State.storeW, hs1_umin, hs1_gm.len_head, u.isLt])
      simpa [wld, wv, s3, s2, State.charge, State.setV, State.storeW, hs1_umin] using hld)
  have hs4_gm : GraphMem G s4 :=
    hs1_gm.frame rfl
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW])
      (fun _ => rfl) (fun _ => rfl)
      (fun a ha i => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW])
      (fun _ => rfl)
  -- Transfer `HeapInv` from `s1.storeW "settled" u.val 1` to `s4`
  have hs4_hi : HeapInv G s4 F1 := by
    have hnone4 : s4.w "NONE" = (s1.storeW "settled" u.val 1).w "NONE" := by
      simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW]
    have hnf4 : (s1.storeW "settled" u.val 1).w "nextFree" ≤ s4.w "nextFree" := by
      simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW]
    have hel_eq : ∀ v : Fin G.n, Eligible G s4 v ↔ Eligible G (s1.storeW "settled" u.val 1) v := by
      intro v; simp [Eligible, s4, s3, s2, State.charge, State.setW, State.setV, State.storeW]
    refine ⟨?_, ?_, hs1_hi_set.roots_eq, ?_, ?_, hs1_hi_set.nodup, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_hi_set.nextFree_le
    · simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_hi_set.rootsLen_eq
    · intro t ht
      exact (hs1_hi_set.trees_valid t ht).congr ((List.nodup_flatMap.mp hs1_hi_set.nodup).1 t ht)
        hnone4 hnf4 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl)
    · intro t ht; simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_hi_set.roots_full t ht
    · intro i hi
      have hi' : i < (s1.storeW "settled" u.val 1).w "maxRankCap" := by
        simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hi
      simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_hi_set.A_empty i hi'
    · intro x hx
      rcases hs1_hi_set.node_item x hx with h0 | ⟨v, h1, h2, h3, h4⟩
      · exact Or.inl (by simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using h0)
      · exact Or.inr ⟨v, h1, (hel_eq v).mpr h2, h3, h4⟩
    · intro v hv; exact hs1_hi_set.elig_pos v ((hel_eq v).mp hv)
    · intro v hv
      have h0 := hs1_hi_set.not_elig_pos v (fun h => hv ((hel_eq v).mpr h))
      simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using h0
    · simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_hi_set.min_spec
  -- Verify preconditions for `run_relaxLoop` at `s4`
  have hs4_labels : memLabels G s4 = memLabels G st :=
    memLabels_congr (fun i => hs1_rs "reach" (by simp) i) (fun i => hs1_va "dist" i)
  have hs4_settled : ∀ i, s4.wa "settled" i = if i = u.val then 1 else st.wa "settled" i := by
    intro i
    show (s1.storeW "settled" u.val 1).wa "settled" i = _
    simp [State.storeW, hs1_rs "settled" (by simp) i]
  have hs4_closed_exact : ∀ v : Fin G.n, s4.wa "settled" v.val ≠ 0 → memLabels G s4 v = G.dist s v := by
    intro v hv
    rw [hs4_labels]
    rw [hs4_settled] at hv
    by_cases hvu : v = u
    · subst hvu; exact hu_exact
    · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      rw [if_neg hne_val] at hv
      exact hdijk.exactClosed v hv
  have hs4_reach_set : reachedSet G s4 = reachedSet G st :=
    reachedSet_congr (fun i => hs1_rs "reach" (by simp) i)
  have hs4_nf_budget : s4.w "nextFree" ≤ (reachedSet G s4).card + outEdgesSum G (closedSet G st) := by
    rw [hs4_reach_set]
    have : s4.w "nextFree" = st.w "nextFree" := by
      simpa [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW] using hs1_nf
    omega
  have hproc_bound : outEdgesSum G (closedSet G st) + (outEdges G u).length ≤ G.m := by
    rw [← outEdgesSum_insert hu_not_closed]
    exact outEdgesSum_le_m G (insert u (closedSet G st))
  -- 3. Execute edge relaxation loop via `run_relaxLoop`
  obtain ⟨st', F', hrl_run, hst'_gm, hst'_hi, hst'_set, hst'_dec, hst'_up, hst'_out,
    hst'_nf, hst'_cost, hst'_w⟩ :=
    run_relaxLoop (s := s) (u := u) (es := outEdges G u) (processed := outEdgesSum G (closedSet G st))
      hs4_gm hs4_hi hs4_closed_exact (by rw [hs4_labels]; exact hdijk.upper)
      (by rw [hs4_settled]; simp)
      (by show s1.wa "reach" u.val ≠ 0; rw [hs1_rs "reach" (by simp)]; exact hel_u.1)
      (by show s4.v "du" = s4.va "dist" u.val; simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW])
      (by have he4 : s4.w "e" = s4.wa "head" u.val := by
            simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW]
          rw [he4]; exact hs4_gm.adj_rep u)
      (fun e he => by simp [outEdges] at he; exact he)
      hs4_nf_budget hproc_bound
  -- 4. Establish `DijkstraInv`, `closedSet`, `Reachable`, `nextFree`, and amortized cost
  have hclosed_eq_s4 : closedSet G s4 = insert u (closedSet G st) := by
    ext v; simp only [closedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hs4_settled]
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      simp [hvu, hne_val]
  have hmemClosed_eq_s4 : memClosed G s4 = insert u (memClosed G st) := by
    ext v; simp only [memClosed, Set.mem_setOf_eq, Set.mem_insert_iff, hs4_settled]
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      simp [hvu, hne_val]
  have hclosed_eq' : closedSet G st' = insert u (closedSet G st) :=
    (closedSet_congr hst'_set).trans hclosed_eq_s4
  have hmemClosed_eq' : memClosed G st' = insert u (memClosed G st) :=
    (memClosed_congr hst'_set).trans hmemClosed_eq_s4
  have hdijk' : DijkstraInv s (memClosed G st') (memLabels G st') := by
    rw [hmemClosed_eq']
    have hdec' : ∀ v : Fin G.n, memLabels G st' v ≤ memLabels G st v := by
      intro v; simpa [hs4_labels] using hst'_dec v
    have hu_fix : memLabels G st' u = memLabels G st u :=
      le_antisymm (hdec' u) (hu_exact.le.trans (hst'_up u))
    refine hdijk.step hu_exact hdec' hst'_up (fun e he => ?_)
    have he_mem : e ∈ outEdges G u := by simp [outEdges, he]
    have h1 := hst'_out e he_mem
    rwa [hs4_labels, ← hu_fix] at h1
  have hreach' : ∀ v ∈ closedSet G st', G.Reachable s v := by
    intro v hv
    rw [hclosed_eq', Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · exact hu_reach
    · exact hreach v hv'
  have hnf' : st'.w "nextFree" ≤ (reachedSet G st').card + outEdgesSum G (closedSet G st') := by
    rw [hclosed_eq', outEdgesSum_insert hu_not_closed]
    exact hst'_nf
  have hhd_s4_s1 : forestHollowDeg s4 F1 = forestHollowDeg s1 F1 :=
    forestHollowDeg_congr (by simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW])
      (fun _ _ => rfl)
  have hc2 : s2.cost = s1.cost + 1 := rfl
  have hc3 : s3.cost = s2.cost + 1 := rfl
  have hc4 : s4.cost = s3.cost + 1 := rfl
  refine ⟨st', F', u,
    Runs.seq hdm_run (Runs.seq hs2 (Runs.seq hs3 (Runs.seq hs4 hrl_run))),
    hst'_gm, hst'_hi, hdijk', hu_not_closed, hclosed_eq', hreach', hnf', ?_, ?_⟩
  · omega
  · intro r hr
    rw [hst'_w r hr]
    have h41 : s4.w r = s1.w r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s4, s3, s2, State.charge, State.setW, State.setV, State.storeW]
    rw [h41]
    exact hs1_w r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)

/-! ### Main Priority Queue Loop -/

theorem run_mainLoop {G : Graph} {s : Fin G.n} {st : Memory} {F : List HTree}
    (gm : GraphMem G st)
    (hi : HeapInv G st F)
    (hdijk : DijkstraInv s (memClosed G st) (memLabels G st))
    (hreach : ∀ v ∈ closedSet G st, G.Reachable s v)
    (hnf : st.w "nextFree" ≤ (reachedSet G st).card + outEdgesSum G (closedSet G st)) :
    ∃ (r : Memory) (done : Finset (Fin G.n)),
      Runs (Stmt.while (wv "minIdx" <ʷ wv "NONE") stmtDijkstraStep) st r ∧
      r.Solves G s ∧
      closedSet G st ⊆ done ∧
      (∀ v ∈ done, G.Reachable s v) ∧
      r.cost ≤ st.cost + 45 * (F.length + forestHollowDeg st F) +
        (90 * st.w "maxRankCap" + 36) * (done.card - (closedSet G st).card) +
        200 * (outEdgesSum G done - outEdgesSum G (closedSet G st)) + 1 := by
  have hmain : ∀ (R : ℕ) (cur : Memory) (Fc : List HTree),
      G.n - (closedSet G cur).card ≤ R →
      GraphMem G cur →
      HeapInv G cur Fc →
      DijkstraInv s (memClosed G cur) (memLabels G cur) →
      (∀ v ∈ closedSet G cur, G.Reachable s v) →
      cur.w "nextFree" ≤ (reachedSet G cur).card + outEdgesSum G (closedSet G cur) →
      ∃ (r : Memory) (done : Finset (Fin G.n)),
        Runs (Stmt.while (wv "minIdx" <ʷ wv "NONE") stmtDijkstraStep) cur r ∧
        r.Solves G s ∧
        closedSet G cur ⊆ done ∧
        (∀ v ∈ done, G.Reachable s v) ∧
        r.cost ≤ cur.cost + 45 * (Fc.length + forestHollowDeg cur Fc) +
          (90 * cur.w "maxRankCap" + 36) * (done.card - (closedSet G cur).card) +
          200 * (outEdgesSum G done - outEdgesSum G (closedSet G cur)) + 1 := by
    intro R
    induction R with
    | zero =>
      intro cur Fc hR cgm chi cdijk creach cnf
      have hcard_eq : (closedSet G cur).card = G.n := by
        have hle : (closedSet G cur).card ≤ G.n := by simpa using (closedSet G cur).card_le_univ
        omega
      have hall_closed : ∀ v : Fin G.n, v ∈ closedSet G cur := by
        intro v
        have huniv : closedSet G cur = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard_eq)
        rw [huniv]; exact Finset.mem_univ v
      have hmin_none : cur.w "minIdx" = cur.w "NONE" := by
        by_contra hne
        obtain ⟨_, _, u, _, _, _, hel_u, _, _, _⟩ := chi.min_is_global_min cgm hne
        have hu := hall_closed u
        simp [closedSet, hel_u.2] at hu
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hcond : evalW cur (wv "minIdx" <ʷ wv "NONE") = some 0 := by
        change evalW cur (WExpr.lt (WExpr.var "minIdx") (WExpr.var "NONE")) = some 0
        rw [evalW_lt (evalW_var cur "minIdx") (evalW_var cur "NONE") hc1, hmin_none]; simp
      have hsolves : (cur.charge 1).Solves G s := by
        refine ⟨cgm.len_reach, cgm.len_dist, ?_⟩
        exact cdijk.solves (fun v hv => hv.1 (mem_closedSet_iff.mp (hall_closed v)))
      refine ⟨cur.charge 1, closedSet G cur, Runs.while_stop hcond, hsolves,
        Finset.Subset.refl _, creach, ?_⟩
      show cur.cost + 1 ≤ _
      omega
    | succ r' ih =>
      intro cur Fc hR cgm chi cdijk creach cnf
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      by_cases hmin_none : cur.w "minIdx" = cur.w "NONE"
      · have hcond : evalW cur (wv "minIdx" <ʷ wv "NONE") = some 0 := by
          change evalW cur (WExpr.lt (WExpr.var "minIdx") (WExpr.var "NONE")) = some 0
          rw [evalW_lt (evalW_var cur "minIdx") (evalW_var cur "NONE") hc1, hmin_none]; simp
        have hsolves : (cur.charge 1).Solves G s := by
          refine ⟨cgm.len_reach, cgm.len_dist, ?_⟩
          exact cdijk.solves (fun v hv =>
            chi.no_eligible_of_min_none cgm hmin_none v (eligible_iff_pending.mpr hv))
        refine ⟨cur.charge 1, closedSet G cur, Runs.while_stop hcond, hsolves,
          Finset.Subset.refl _, creach, ?_⟩
        show cur.cost + 1 ≤ _
        omega
      · obtain ⟨hmin_lt, _, _, _, _, _, _, _, _, _⟩ := chi.min_is_global_min cgm hmin_none
        have hmin_lt_none : cur.w "minIdx" < cur.w "NONE" := by
          have := chi.nextFree_le; rw [cgm.w_NONE]; omega
        have hcond : evalW cur (wv "minIdx" <ʷ wv "NONE") = some 1 := by
          change evalW cur (WExpr.lt (WExpr.var "minIdx") (WExpr.var "NONE")) = some 1
          rw [evalW_lt (evalW_var cur "minIdx") (evalW_var cur "NONE") hc1]
          simp [hmin_lt_none]
        -- Charge 1 for while-condition check before `stmtDijkstraStep`
        let c1 := cur.charge 1
        have hc1_gm : GraphMem G c1 := cgm.frame rfl (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        have hc1_hi : HeapInv G c1 Fc :=
          ⟨chi.nextFree_le, chi.rootsLen_eq, chi.roots_eq,
           fun t ht => (chi.trees_valid t ht).congr ((List.nodup_flatMap.mp chi.nodup).1 t ht)
             rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
             (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
           chi.roots_full, chi.nodup, chi.A_empty, chi.node_item, chi.elig_pos, chi.not_elig_pos, chi.min_spec⟩
        obtain ⟨nxt, Fnxt, u, hstep_run, hnxt_gm, hnxt_hi, hnxt_dijk, hu_not, hnxt_closed,
          hnxt_reach, hnxt_nf, hnxt_cost, hnxt_w⟩ :=
          run_dijkstraStep hc1_gm hc1_hi cdijk creach cnf hmin_none
        have hcs_c1 : closedSet G c1 = closedSet G cur := rfl
        rw [hcs_c1] at hu_not hnxt_closed
        have hcard_nxt : (closedSet G nxt).card = (closedSet G cur).card + 1 := by
          rw [hnxt_closed, Finset.card_insert_of_notMem hu_not]
        have hR_nxt : G.n - (closedSet G nxt).card ≤ r' := by
          have hlt : (closedSet G cur).card < G.n := by
            have hle : (insert u (closedSet G cur)).card ≤ G.n := by
              simpa using (insert u (closedSet G cur)).card_le_univ
            rw [Finset.card_insert_of_notMem hu_not] at hle
            omega
          omega
        obtain ⟨res, done, hrec_run, hres_solves, hsub_nxt, hdone_reach, hres_cost⟩ :=
          ih nxt Fnxt hR_nxt hnxt_gm hnxt_hi hnxt_dijk hnxt_reach hnxt_nf
        have hsub_cur : closedSet G cur ⊆ done := by
          intro v hv; exact hsub_nxt (by rw [hnxt_closed]; exact Finset.mem_insert_of_mem hv)
        have hcard_le_done : (closedSet G nxt).card ≤ done.card := Finset.card_le_card hsub_nxt
        have hout_nxt : outEdgesSum G (closedSet G nxt) = outEdgesSum G (closedSet G cur) + (outEdges G u).length := by
          rw [hnxt_closed, outEdgesSum_insert hu_not]
        have hout_le_done : outEdgesSum G (closedSet G nxt) ≤ outEdgesSum G done :=
          Finset.sum_le_sum_of_subset hsub_nxt
        have hmax_c1 : c1.w "maxRankCap" = cur.w "maxRankCap" := rfl
        have hmax_eq : nxt.w "maxRankCap" = cur.w "maxRankCap" := (hnxt_w "maxRankCap" (by simp)).trans hmax_c1
        have hhd_c1 : forestHollowDeg c1 Fc = forestHollowDeg cur Fc :=
          forestHollowDeg_congr rfl (fun _ _ => rfl)
        have hc1_cost : c1.cost = cur.cost + 1 := rfl
        refine ⟨res, done, Runs.while_step hcond (by omega) hstep_run hrec_run,
          hres_solves, hsub_cur, hdone_reach, ?_⟩
        rw [hmax_eq, hcard_nxt, hout_nxt] at hres_cost
        rw [hhd_c1, hc1_cost, hmax_c1] at hnxt_cost
        have hdiff_card : done.card - (closedSet G cur).card =
            (done.card - ((closedSet G cur).card + 1)) + 1 := by omega
        have hdiff_out : outEdgesSum G done - outEdgesSum G (closedSet G cur) =
            (outEdgesSum G done - (outEdgesSum G (closedSet G cur) + (outEdges G u).length)) +
              (outEdges G u).length := by omega
        rw [hdiff_card, hdiff_out]
        rw [Nat.mul_add (90 * cur.w "maxRankCap" + 36), Nat.mul_one, Nat.mul_add 200]
        omega
  exact hmain (G.n - (closedSet G st).card) st F le_rfl gm hi hdijk hreach hnf

/-! ### Top-Level Exact Cost Theorem for `hollowDijkstraProgram` -/

theorem hollow_dijkstra_exact_cost :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (G : Graph) (s : Fin G.n),
      ∃ fuel r k, hollowDijkstraProgram.run fuel G s = some r ∧ r.Solves G s ∧
        k ≤ G.n ∧ k ≤ G.m + 1 ∧ (r.cost : ℝ) ≤ C0 * hollowWorkBudget G.n G.m k := by
  refine ⟨400, by norm_num, ?_⟩
  intro G s
  obtain ⟨st, F, hsetup_run, gm, hi, hdijk, hclosed0, hnf0, hsetup_cost⟩ := run_setup G s
  have hcs0 : closedSet G st = ∅ := closedSet_eq_empty_of_memClosed hclosed0
  obtain ⟨r, done, hloop_run, hsolves, _, hdone_reach, hloop_cost⟩ :=
    run_mainLoop gm hi hdijk
      (by intro v hv; rw [hcs0] at hv; exact (Finset.notMem_empty v hv).elim)
      (by rw [hcs0, outEdgesSum_empty, Nat.add_zero]; exact hnf0)
  have hfull_run : Runs hollowDijkstraProgram.body (initState hollowDijkstraProgram G s) r :=
    Runs.seq hsetup_run hloop_run
  obtain ⟨fuel, hfuel⟩ := hfull_run
  obtain ⟨hk_n, hk_m⟩ := reachable_finset_card_le done hdone_reach
  refine ⟨fuel, r, done.card, hfuel, hsolves, hk_n, hk_m, ?_⟩
  -- Pure natural-number bound: `r.cost ≤ 400 * (G.n + G.m + done.card * (Nat.log 2 (G.n + G.m + 1) + 1))`
  have hlog_le : Nat.log 2 (G.n + G.m + 1) + 1 ≤ G.n + G.m + 1 := by
    have h1 : Nat.log 2 (G.n + G.m + 1) < 2 ^ Nat.log 2 (G.n + G.m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 (G.n + G.m + 1) ≤ G.n + G.m + 1 :=
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    omega
  have hmax_eq : st.w "maxRankCap" = 2 * Nat.log 2 (G.n + G.m + 1) + 4 :=
    gm.w_maxRankCap
  have hout_le : outEdgesSum G done ≤ G.m := outEdgesSum_le_m G done
  have hn_pos : 1 ≤ G.n := Fin.pos s
  rw [hcs0, Finset.card_empty, outEdgesSum_empty, Nat.sub_zero, Nat.sub_zero, hmax_eq] at hloop_cost
  have hterm_k : (90 * (2 * Nat.log 2 (G.n + G.m + 1) + 4) + 36) * done.card ≤
      396 * (done.card * (Nat.log 2 (G.n + G.m + 1) + 1)) := by
    have h1 : 90 * (2 * Nat.log 2 (G.n + G.m + 1) + 4) + 36 ≤ 396 * (Nat.log 2 (G.n + G.m + 1) + 1) := by
      omega
    calc (90 * (2 * Nat.log 2 (G.n + G.m + 1) + 4) + 36) * done.card
        ≤ (396 * (Nat.log 2 (G.n + G.m + 1) + 1)) * done.card := Nat.mul_le_mul_right _ h1
      _ = 396 * (done.card * (Nat.log 2 (G.n + G.m + 1) + 1)) := by ring
  have hnat_cost : r.cost ≤
      400 * (G.n + G.m + done.card * (Nat.log 2 (G.n + G.m + 1) + 1)) := by
    omega
  have hreal_cost : (r.cost : ℝ) ≤
      (400 : ℝ) * ((G.n : ℝ) + (G.m : ℝ) + (done.card : ℝ) * ((Nat.log 2 (G.n + G.m + 1) : ℝ) + 1)) := by
    exact_mod_cast hnat_cost
  simpa [hollowWorkBudget] using hreal_cost

end HollowSSSP
