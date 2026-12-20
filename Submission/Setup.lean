import Submission.SetupAdj
import Submission.InsertDecrease
import Submission.Distances
import Submission.RelaxEdge

/-!
Complete big-step verification of `Code.stmtSetup`, composing `run_setup_before_insert`
(`Submission.SetupAdj`) with `run_insert` (`Submission.InsertDecrease`) to establish the
initial `GraphMem`, `HeapInv`, `DijkstraInv`, `nextFree`, and amortized-potential cost bounds.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped ENNReal NNReal

/-- Full big-step verification of `Code.stmtSetup` from `initState hollowDijkstraProgram G s`. -/
theorem run_setup (G : Graph) (s : Fin G.n) :
    ∃ (st : Memory) (F : List HTree),
      Runs Code.stmtSetup (initState hollowDijkstraProgram G s) st ∧
      GraphMem G st ∧
      HeapInv G st F ∧
      DijkstraInv s (memClosed G st) (memLabels G st) ∧
      memClosed G st = ∅ ∧
      st.w "nextFree" ≤ (reachedSet G st).card ∧
      st.cost + 45 * (F.length + forestHollowDeg st F) ≤
        35 * (G.n + G.m + 1) + 20 * (Nat.log 2 (G.n + G.m + 1) + 1) + 100 := by
  obtain ⟨st0, st_pre, h⟩ := run_setup_before_insert G s
  have hnf_pre : st_pre.w "nextFree" = 0 :=
    (h.pre_w_other "nextFree" (by decide)).trans h.nextFree0
  have hnf_lt : st_pre.w "nextFree" < G.n + G.m := by
    have hn : 0 < G.n := h.gm0.n_pos
    omega
  obtain ⟨st, hrun_ins, gm, hi, hnf', hhdeg, hcost_ins, hframe⟩ :=
    run_insert (G := G) (st0 := st0) (st := st_pre) (F := []) (v := s) (k := 0)
      h.gm_pre
      h.heap0
      (fun r hr => h.pre_w_other r (by intro heq; subst heq; simp at hr))
      (fun a ha i => h.pre_wa_other a i (Or.inl (by intro heq; subst heq; simp at ha)))
      (fun i => h.pre_va_other "key" i (Or.inl (by decide)))
      (fun u hu =>
        have hne : u.val ≠ s.val := fun heq => hu (Fin.ext heq)
        ⟨h.pre_wa_other "reach" u.val (Or.inr hne),
         h.pre_va_other "dist" u.val (Or.inr hne)⟩)
      (h.reach0 s)
      (h.settled0 s)
      h.pre_wa_reach_s
      h.pre_va_dist_s
      h.pre_w_vins
      h.pre_v_kins
      hnf_lt
  let F : List HTree := [.node (st_pre.w "nextFree") []]
  have hclosed : memClosed G st = ∅ := by
    ext v
    simp only [memClosed, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rw [hframe.wa_static "settled" (by simp)]
    exact h.settled_pre v
  have hlabels : memLabels G st = initLabels s := by
    rw [← h.memLabels_pre]
    funext v
    simp only [memLabels, State.label]
    rw [hframe.wa_static "reach" (by simp), hframe.va_static "dist" (by simp)]
  have hdijk : DijkstraInv s (memClosed G st) (memLabels G st) := by
    rw [hclosed, hlabels]
    exact init_dijkstraInv s
  have hs_mem : s ∈ reachedSet G st := by
    simp only [reachedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hframe.wa_static "reach" (by simp), h.pre_wa_reach_s]
    decide
  have hnf_le_card : st.w "nextFree" ≤ (reachedSet G st).card := by
    have hcard : 1 ≤ (reachedSet G st).card := Finset.card_pos.mpr ⟨s, hs_mem⟩
    omega
  have hhdeg0 : forestHollowDeg st F = 0 := by
    simpa [F, forestHollowDeg] using hhdeg
  have hcost_bound :
      st.cost + 45 * (F.length + forestHollowDeg st F) ≤
        35 * (G.n + G.m + 1) + 20 * (Nat.log 2 (G.n + G.m + 1) + 1) + 100 := by
    have hpre_le := h.cost_pre_le
    have hFlen : F.length = 1 := rfl
    rw [hFlen, hhdeg0]
    omega
  exact ⟨st, F, h.compose st hrun_ins, gm, hi, hdijk, hclosed, hnf_le_card, hcost_bound⟩

end HollowSSSP
