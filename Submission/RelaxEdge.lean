import Submission.InsertDecrease
import Submission.Distances

/-!
Symbolic execution, correctness, and amortized cost analysis for:
- `Code.stmtRelaxEdge` (`run_relaxEdge`)
- `Stmt.while (Code.wv "e" <ʷ Code.wv "m") Code.stmtRelaxEdge` (`run_relaxLoop`)

Uses `run_insert` and `run_decreaseKey` from `Submission.InsertDecrease`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped ENNReal NNReal Code

/-- Finset of vertices currently marked reachable (`reach[v] ≠ 0`). -/
def reachedSet (G : Graph) (st : Memory) : Finset (Fin G.n) :=
  Finset.univ.filter (fun v : Fin G.n => st.wa "reach" v.val ≠ 0)

theorem reachedSet_card_le (G : Graph) (st : Memory) : (reachedSet G st).card ≤ G.n := by
  simpa [Fintype.card_fin] using (reachedSet G st).card_le_univ

theorem reachedSet_congr {G : Graph} {s t : Memory} (h : ∀ i, t.wa "reach" i = s.wa "reach" i) :
    reachedSet G t = reachedSet G s := by
  ext v
  simp [reachedSet, h]

theorem reachedSet_card_insert {G : Graph} {s t : Memory} {v : Fin G.n}
    (h0 : s.wa "reach" v.val = 0)
    (h1 : t.wa "reach" v.val ≠ 0)
    (hother : ∀ z : Fin G.n, z ≠ v → t.wa "reach" z.val = s.wa "reach" z.val) :
    (reachedSet G t).card = (reachedSet G s).card + 1 := by
  have hv_not : v ∉ reachedSet G s := by
    simp [reachedSet, h0]
  have heq : reachedSet G t = insert v (reachedSet G s) := by
    ext z
    simp only [reachedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hzv : z = v
    · subst hzv; simp [h1]
    · simp [hzv, hother z hzv]
  rw [heq, Finset.card_insert_of_notMem hv_not]

private theorem adjListRep_congr {s t : Memory} {G : Graph} {ptr : ℕ} {es : List (Fin G.m)}
    (h : AdjListRep s G ptr es) (he : ∀ i, t.wa "enext" i = s.wa "enext" i) :
    AdjListRep t G ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e rest ih =>
    rcases h with ⟨rfl, hrest⟩
    exact ⟨rfl, by rw [he]; exact ih hrest⟩

private theorem memLabels_of_reach_ne_zero {G : Graph} {st : Memory} {v : Fin G.n}
    (h : st.wa "reach" v.val ≠ 0) :
    memLabels G st v = (st.va "dist" v.val : ℝ≥0∞) := by
  simp [memLabels, State.label, h]

private theorem memLabels_of_reach_zero {G : Graph} {st : Memory} {v : Fin G.n}
    (h : st.wa "reach" v.val = 0) :
    memLabels G st v = ⊤ := by
  simp [memLabels, State.label, h]

private theorem memLabels_congr {G : Graph} {s t : Memory} {v : Fin G.n}
    (hr : t.wa "reach" v.val = s.wa "reach" v.val)
    (hd : t.va "dist" v.val = s.va "dist" v.val) :
    memLabels G t v = memLabels G s v := by
  simp [memLabels, State.label, hr, hd]

private theorem heapInv_congr_fields {G : Graph} {s t : Memory} {F : List HTree}
    (hi : HeapInv G s F)
    (hw : ∀ r ∈ (["maxRankCap", "NONE", "nextFree", "rootsLen", "minIdx"] : List String),
      t.w r = s.w r)
    (hwa : ∀ a ∈ (["roots", "item", "isRoot", "rank", "child", "next", "A", "pos", "reach", "settled"] : List String),
      ∀ i, t.wa a i = s.wa a i)
    (hva : ∀ a ∈ (["key", "dist"] : List String), ∀ i, t.va a i = s.va a i) :
    HeapInv G t F ∧ forestHollowDeg t F = forestHollowDeg s F := by
  have hnf : t.w "nextFree" = s.w "nextFree" := hw "nextFree" (by simp)
  have hnone : t.w "NONE" = s.w "NONE" := hw "NONE" (by simp)
  have hrl : t.w "rootsLen" = s.w "rootsLen" := hw "rootsLen" (by simp)
  have hmin : t.w "minIdx" = s.w "minIdx" := hw "minIdx" (by simp)
  have hmrc : t.w "maxRankCap" = s.w "maxRankCap" := hw "maxRankCap" (by simp)
  have helig : ∀ v : Fin G.n, Eligible G t v ↔ Eligible G s v := fun v => by
    simp only [Eligible, hwa "reach" (by simp), hwa "settled" (by simp)]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, hi.nodup, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnf]; exact hi.nextFree_le
    · rw [hrl]; exact hi.rootsLen_eq
    · intro i hlt; rw [hwa "roots" (by simp)]; exact hi.roots_eq i hlt
    · intro tr htr
      have hnd := (List.nodup_flatMap.mp hi.nodup).1 tr htr
      exact (hi.trees_valid tr htr).congr hnd hnone (by rw [hnf])
        (fun x _ => hwa "isRoot" (by simp) x)
        (fun x _ => hwa "item" (by simp) x)
        (fun x _ => hva "key" (by simp) x)
        (fun x _ => hwa "rank" (by simp) x)
        (fun x _ => hwa "child" (by simp) x)
        (fun x _ _ => hwa "next" (by simp) x)
    · intro tr htr; rw [hwa "item" (by simp), hnone]; exact hi.roots_full tr htr
    · intro i hlt; rw [hwa "A" (by simp), hnone]; exact hi.A_empty i (hmrc ▸ hlt)
    · intro u hu
      rw [hwa "item" (by simp), hnone]
      rcases hi.node_item u hu with hhol | ⟨v, hvitem, hvel, hvpos, hvkey⟩
      · exact Or.inl hhol
      · refine Or.inr ⟨v, hvitem, (helig v).mpr hvel, ?_, ?_⟩
        · rw [hwa "pos" (by simp)]; exact hvpos
        · rw [hva "key" (by simp), hva "dist" (by simp)]; exact hvkey
    · intro v hv
      rw [hwa "pos" (by simp), hwa "item" (by simp)]
      exact hi.elig_pos v ((helig v).mp hv)
    · intro v hv
      rw [hwa "pos" (by simp), hnone]
      exact hi.not_elig_pos v (fun h => hv ((helig v).mpr h))
    · rcases hi.min_spec with ⟨hF, hmn⟩ | ⟨tr, htr, hroot, hall⟩
      · exact Or.inl ⟨hF, by rw [hmin, hnone]; exact hmn⟩
      · refine Or.inr ⟨tr, htr, by rw [hmin]; exact hroot, fun tr' htr' => ?_⟩
        rw [hva "key" (by simp), hva "key" (by simp)]
        exact hall tr' htr'
  · simp only [forestHollowDeg]
    congr 1
    exact List.map_congr_left fun tr _ => HTree.hollowDeg_congr hnone fun x _ => hwa "item" (by simp) x

private theorem graphMem_charge {G : Graph} {s : Memory} (gm : GraphMem G s) (c : ℕ) :
    GraphMem G (s.charge c) :=
  gm.frame rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

private theorem heapInv_charge {G : Graph} {s : Memory} {F : List HTree} (hi : HeapInv G s F) (c : ℕ) :
    HeapInv G (s.charge c) F ∧ forestHollowDeg (s.charge c) F = forestHollowDeg s F :=
  heapInv_congr_fields hi (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem step_advance_e {G : Graph} {s : Memory} {F : List HTree} {e : Fin G.m}
    (gm : GraphMem G s) (hi : HeapInv G s F) (he : s.w "e" = e.val) :
    let s' := (s.setW "e" (s.wa "enext" e.val)).charge 1
    Runs (.wset "e" (Code.wld "enext" (Code.wv "e"))) s s' ∧
    GraphMem G s' ∧
    HeapInv G s' F ∧
    forestHollowDeg s' F = forestHollowDeg s F := by
  let s' := (s.setW "e" (s.wa "enext" e.val)).charge 1
  have hrun : Runs (.wset "e" (Code.wld "enext" (Code.wv "e"))) s s' := by
    have hlt : s.w "e" < s.wlen "enext" := by rw [he, gm.len_enext]; exact e.isLt
    have hl : evalW s (Code.wld "enext" (Code.wv "e")) = some (s.wa "enext" e.val) := by
      simpa [Code.wld, Code.wv, he] using evalW_load (evalW_var s "e") hlt
    exact Runs.wset hl
  have gm' : GraphMem G s' :=
    gm.frame rfl
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  have ⟨hi', hdeg'⟩ :=
    heapInv_congr_fields (t := s') hi
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact ⟨hrun, gm', hi', hdeg'⟩

/-! ### Single edge relaxation (`Code.stmtRelaxEdge`) -/

theorem run_relaxEdge {G : Graph} {s u : Fin G.n} {st : Memory} {F : List HTree}
    {e : Fin G.m} {processed : ℕ}
    (gm : GraphMem G st)
    (hi : HeapInv G st F)
    (hclosed_exact : ∀ v : Fin G.n, st.wa "settled" v.val ≠ 0 → memLabels G st v = G.dist s v)
    (hvalid : ∀ v : Fin G.n, G.dist s v ≤ memLabels G st v)
    (hu_settled : st.wa "settled" u.val ≠ 0)
    (hu_reach : st.wa "reach" u.val ≠ 0)
    (hdu : st.v "du" = st.va "dist" u.val)
    (he_eq : st.w "e" = e.val)
    (he_src : G.src e = u)
    (hnf_budget : st.w "nextFree" ≤ (reachedSet G st).card + processed)
    (hproc_bound : processed + 1 ≤ G.m) :
    ∃ (st' : Memory) (F' : List HTree),
      Runs Code.stmtRelaxEdge st st' ∧
      GraphMem G st' ∧
      HeapInv G st' F' ∧
      st'.w "e" = st.wa "enext" e.val ∧
      st'.v "du" = st.v "du" ∧
      (∀ i, st'.wa "enext" i = st.wa "enext" i) ∧
      (∀ i, st'.wa "settled" i = st.wa "settled" i) ∧
      st'.wa "reach" u.val = st.wa "reach" u.val ∧
      st'.va "dist" u.val = st.va "dist" u.val ∧
      (∀ v : Fin G.n, memLabels G st' v ≤ memLabels G st v) ∧
      (∀ v : Fin G.n, G.dist s v ≤ memLabels G st' v) ∧
      memLabels G st' (G.dst e) ≤ memLabels G st u + (G.w e : ℝ≥0∞) ∧
      st'.w "nextFree" ≤ (reachedSet G st').card + (processed + 1) ∧
      st'.cost + 45 * (F'.length + forestHollowDeg st' F') ≤
        st.cost + 45 * (F.length + forestHollowDeg st F) + 190 ∧
      (∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE"] : List String),
        st'.w r = st.w r) := by
  have hcap := gm.cap_bounds
  have hcap1 : 1 < st.cap := by omega
  let v := G.dst e
  have hv_lt : v.val < G.n := v.isLt
  have hdst_e : st.wa "dst" e.val = v.val := gm.dst_eq e
  have hw_e : st.va "w" e.val = G.w e := gm.w_eq e
  have hlabel_u : memLabels G st u = (st.v "du" : ℝ≥0∞) := by
    rw [hdu, memLabels_of_reach_ne_zero hu_reach]
  have hdist_u : G.dist s u = (st.v "du" : ℝ≥0∞) := by
    rw [← hclosed_exact u hu_settled, hlabel_u]
  have htri : G.dist s v ≤ ((st.v "du" + G.w e : ℝ≥0) : ℝ≥0∞) := by
    have h := Graph.dist_edge s e
    rw [he_src, hdist_u] at h
    simpa [ENNReal.coe_add] using h
  -- Step 1: v_dst := dst[e]
  let s1 := (st.setW "v_dst" v.val).charge 1
  have h1 : Runs (.wset "v_dst" (Code.wld "dst" (Code.wv "e"))) st s1 := by
    have hl : evalW st (Code.wld "dst" (Code.wv "e")) = some v.val := by
      have hlt : st.w "e" < st.wlen "dst" := by rw [he_eq, gm.len_dst]; exact e.isLt
      simpa [Code.wld, Code.wv, he_eq, hdst_e] using evalW_load (evalW_var st "e") hlt
    exact Runs.wset hl
  have htest_set : evalW s1 (Code.wld "settled" (Code.wv "v_dst")) = some (st.wa "settled" v.val) := by
    have hlt : s1.w "v_dst" < s1.wlen "settled" := by
      simp [s1, State.charge, State.setW, gm.len_settled, hv_lt]
    simpa [s1, State.charge, State.setW, Code.wld, Code.wv] using evalW_load (evalW_var s1 "v_dst") hlt
  -- Split on settled[v]
  by_cases hv_set : st.wa "settled" v.val ≠ 0
  · -- Branch A: v is already settled
    let s2 := s1.charge 1
    let s3 := s2.charge 1
    have hgm3 : GraphMem G s3 :=
      gm.frame rfl
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    have ⟨hhi3, hdeg3⟩ :=
      heapInv_congr_fields (t := s3) hi
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have ⟨hadv, gm', hi', hdeg'⟩ := step_advance_e hgm3 hhi3 (e := e) he_eq
    let s4 := (s3.setW "e" (s3.wa "enext" e.val)).charge 1
    have hrun : Runs Code.stmtRelaxEdge st s4 :=
      Runs.seq h1 (Runs.seq (Runs.ite_true htest_set hv_set (Runs.skip s2)) hadv)
    refine ⟨s4, F, hrun, gm', hi', rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
      fun _ => le_rfl, hvalid, ?_, ?_, ?_, ?_⟩
    · change memLabels G st v ≤ memLabels G st u + (G.w e : ℝ≥0∞)
      rw [hclosed_exact v hv_set, hlabel_u]
      simpa [ENNReal.coe_add] using htri
    · change st.w "nextFree" ≤ (reachedSet G st).card + (processed + 1)
      omega
    · have hcost4 : s4.cost = st.cost + 4 := rfl
      rw [hdeg', hdeg3, hcost4]; omega
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · push Not at hv_set
    -- v is not settled, so v ≠ u
    have hvu : v ≠ u := fun heq => hu_settled (heq ▸ hv_set)
    let cand : ℝ≥0 := st.v "du" + G.w e
    let s2 := s1.charge 1
    let s3 := (s2.setV "cand_d" cand).charge 1
    have h3 : Runs (.vset "cand_d" (.add (Code.vv "du") (Code.vld "w" (Code.wv "e")))) s2 s3 := by
      have hl : evalV realOps s2 (Code.vld "w" (Code.wv "e")) = some (G.w e) := by
        have hlt : s2.w "e" < s2.vlen "w" := by
          simp [s2, s1, State.charge, State.setW, he_eq, gm.len_w, e.isLt]
        simpa [s2, s1, State.charge, State.setW, Code.vld, Code.wv, he_eq, hw_e] using evalV_load (evalW_var s2 "e") hlt
      exact Runs.vset (evalV_add (evalV_var s2 "du") hl)
    have htest_reach : evalW s3 (Code.wld "reach" (Code.wv "v_dst")) = some (st.wa "reach" v.val) := by
      have hlt : s3.w "v_dst" < s3.wlen "reach" := by
        simp [s3, s2, s1, State.charge, State.setW, State.setV, gm.len_reach, hv_lt]
      simpa [s3, s2, s1, State.charge, State.setW, State.setV, Code.wld, Code.wv] using
        evalW_load (evalW_var s3 "v_dst") hlt
    have hnf_lt : st.w "nextFree" < G.n + G.m := by
      have hcard := reachedSet_card_le G st
      omega
    -- Split on reach[v]
    by_cases hv_reach : st.wa "reach" v.val ≠ 0
    · let s4 := s3.charge 1
      let leBit : ℕ := if st.va "dist" v.val ≤ cand then 1 else 0
      let s5 := (s4.setW "le_old" leBit).charge 1
      have h5 : Runs (.vle "le_old" (Code.vld "dist" (Code.wv "v_dst")) (Code.vv "cand_d")) s4 s5 := by
        have hl : evalV realOps s4 (Code.vld "dist" (Code.wv "v_dst")) = some (st.va "dist" v.val) := by
          have hlt : s4.w "v_dst" < s4.vlen "dist" := by
            simp [s4, s3, s2, s1, State.charge, State.setW, State.setV, gm.len_dist, hv_lt]
          simpa [s4, s3, s2, s1, State.charge, State.setW, State.setV, Code.vld, Code.wv] using
            evalV_load (evalW_var s4 "v_dst") hlt
        exact Runs.vle hl (evalV_var s4 "cand_d") hcap1
      let s6 := s5.charge 1
      by_cases hle : st.va "dist" v.val ≤ cand
      · -- Branch B: v is reachable and dist[v] ≤ cand; skip
        let s7 := s6.charge 1
        have h6 : Runs (.ite (Code.wv "le_old") .skip
            (Code.seqList [.vstore "dist" (Code.wv "v_dst") (Code.vv "cand_d"),
              .wset "v_dec" (Code.wv "v_dst"), .vset "k_dec" (Code.vv "cand_d"),
              Code.stmtDecreaseKey])) s5 s7 :=
          Runs.ite_true (k := 1) (by simp [s5, leBit, hle, Code.wv, State.charge, State.setW])
            (by decide) (Runs.skip s6)
        have hgm7 : GraphMem G s7 :=
          gm.frame rfl
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        have ⟨hhi7, hdeg7⟩ :=
          heapInv_congr_fields (t := s7) hi
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        have ⟨hadv, gm', hi', hdeg'⟩ := step_advance_e hgm7 hhi7 (e := e) he_eq
        let s8 := (s7.setW "e" (s7.wa "enext" e.val)).charge 1
        have hrun : Runs Code.stmtRelaxEdge st s8 :=
          Runs.seq h1 (Runs.seq (Runs.ite_false (by simpa [hv_set] using htest_set)
            (Runs.seq h3 (Runs.ite_true htest_reach hv_reach (Runs.seq h5 h6)))) hadv)
        refine ⟨s8, F, hrun, gm', hi', rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
          fun _ => le_rfl, hvalid, ?_, ?_, ?_, ?_⟩
        · change memLabels G st v ≤ memLabels G st u + (G.w e : ℝ≥0∞)
          rw [memLabels_of_reach_ne_zero hv_reach, hlabel_u]
          have hcoe : ((st.va "dist" v.val : ℝ≥0) : ℝ≥0∞) ≤ (cand : ℝ≥0∞) :=
            ENNReal.coe_le_coe.mpr hle
          simpa [cand, ENNReal.coe_add] using hcoe
        · change st.w "nextFree" ≤ (reachedSet G st).card + (processed + 1)
          omega
        · have hcost8 : s8.cost = st.cost + 8 := rfl
          rw [hdeg', hdeg7, hcost8]; omega
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · -- Branch C: v is reachable and cand < dist[v]; decreaseKey
        let s7 := (s6.storeV "dist" v.val cand).charge 1
        let s8 := (s7.setW "v_dec" v.val).charge 1
        let s9 := (s8.setV "k_dec" cand).charge 1
        have h7 : Runs (.vstore "dist" (Code.wv "v_dst") (Code.vv "cand_d")) s6 s7 := by
          have hlt : s6.w "v_dst" < s6.vlen "dist" := by
            simp [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV, gm.len_dist, hv_lt]
          exact Runs.vstore (evalW_var s6 "v_dst") (evalV_var s6 "cand_d") hlt
        have h8 : Runs (.wset "v_dec" (Code.wv "v_dst")) s7 s8 := Runs.wset (evalW_var s7 "v_dst")
        have h9 : Runs (.vset "k_dec" (Code.vv "cand_d")) s8 s9 := Runs.vset (evalV_var s8 "cand_d")
        have hgm9 : GraphMem G s9 :=
          gm.frame rfl
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        obtain ⟨s_dec, F', hrun_dec, gm_dec, hi_dec, hnf_dec, hpot_dec, hcost_dec, hframe_dec⟩ :=
          run_decreaseKey (st0 := st) (st := s9) (F := F) (v := v) (k := cand)
            hgm9 hi
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun a ha i => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            (fun _ => rfl)
            (fun z hz => by
              simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV,
                State.storeV, Fin.val_ne_of_ne hz])
            ⟨hv_reach, hv_set⟩
            (le_of_not_ge hle)
            (by simp [s9, s8, s7, State.charge, State.setW, State.setV, State.storeV])
            rfl rfl hnf_lt
        have he_dec : s_dec.w "e" = e.val :=
          (hframe_dec.w_static "e" (by simp)).trans he_eq
        have ⟨hadv, gm', hi', hdeg'⟩ := step_advance_e gm_dec hi_dec (e := e) he_dec
        let s' := (s_dec.setW "e" (s_dec.wa "enext" e.val)).charge 1
        have h6 : Runs (.ite (Code.wv "le_old") .skip
            (Code.seqList [.vstore "dist" (Code.wv "v_dst") (Code.vv "cand_d"),
              .wset "v_dec" (Code.wv "v_dst"), .vset "k_dec" (Code.vv "cand_d"),
              Code.stmtDecreaseKey])) s5 s_dec :=
          Runs.ite_false (by simp [s5, leBit, hle, Code.wv, State.charge, State.setW])
            (Runs.seq h7 (Runs.seq h8 (Runs.seq h9 hrun_dec)))
        have hrun : Runs Code.stmtRelaxEdge st s' :=
          Runs.seq h1 (Runs.seq (Runs.ite_false (by simpa [hv_set] using htest_set)
            (Runs.seq h3 (Runs.ite_true htest_reach hv_reach (Runs.seq h5 h6)))) hadv)
        have hreach_eq : ∀ i, s'.wa "reach" i = st.wa "reach" i := fun i =>
          hframe_dec.wa_static "reach" (by simp) i
        have hdist_eq : ∀ i, s'.va "dist" i = if i = v.val then cand else st.va "dist" i := fun i => by
          have h1' : s'.va "dist" i = s9.va "dist" i := hframe_dec.va_static "dist" (by simp) i
          rw [h1']
          simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV, State.storeV]
        have hlabel_v : memLabels G s' v = (cand : ℝ≥0∞) := by
          rw [memLabels_of_reach_ne_zero (by rw [hreach_eq]; exact hv_reach), hdist_eq, ite_eq_left rfl]
        have hlabel_other : ∀ z : Fin G.n, z ≠ v → memLabels G s' z = memLabels G st z := fun z hz =>
          memLabels_congr (hreach_eq z.val) (by rw [hdist_eq, ite_eq_right (Fin.val_ne_of_ne hz)])
        refine ⟨s', F', hrun, gm', hi', ?_, ?_, ?_, ?_, hreach_eq u.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change s_dec.wa "enext" e.val = st.wa "enext" e.val
          exact hframe_dec.wa_static "enext" (by simp) e.val
        · exact hframe_dec.v_static "du" (by simp)
        · intro i; exact hframe_dec.wa_static "enext" (by simp) i
        · intro i; exact hframe_dec.wa_static "settled" (by simp) i
        · rw [hdist_eq, ite_eq_right (Fin.val_ne_of_ne (Ne.symm hvu))]
        · intro z
          by_cases hzv : z = v
          · subst hzv
            rw [hlabel_v, memLabels_of_reach_ne_zero hv_reach]
            exact ENNReal.coe_le_coe.mpr (le_of_not_ge hle)
          · rw [hlabel_other z hzv]
        · intro z
          by_cases hzv : z = v
          · subst hzv; rw [hlabel_v]; exact htri
          · rw [hlabel_other z hzv]; exact hvalid z
        · rw [hlabel_v, hlabel_u]; simp [cand, ENNReal.coe_add]
        · have hrc : reachedSet G s' = reachedSet G st := reachedSet_congr hreach_eq
          have hnf_s' : s'.w "nextFree" = s_dec.w "nextFree" := rfl
          have hnf_s9 : s9.w "nextFree" = st.w "nextFree" := rfl
          rw [hrc, hnf_s']; omega
        · have hcost_s' : s'.cost = s_dec.cost + 1 := rfl
          have hcost_s9 : s9.cost = st.cost + 9 := rfl
          rw [hdeg', hcost_s']
          omega
        · intro r hr
          have hr_mem : r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "u_min", "e", "v_dst"] : List String) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
          have hne_e : r ≠ "e" := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h1' : s'.w r = s_dec.w r := by simp [s', State.charge, State.setW, hne_e]
          have h2' : s9.w r = st.w r := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          exact h1'.trans ((hframe_dec.w_static r hr_mem).trans h2')
    · -- Branch D: v is not yet reachable; insert
      push Not at hv_reach
      let s4 := s3.charge 1
      let s5 := (s4.storeW "reach" v.val 1).charge 1
      let s6 := (s5.storeV "dist" v.val cand).charge 1
      let s7 := (s6.setW "v_ins" v.val).charge 1
      let s8 := (s7.setV "k_ins" cand).charge 1
      have h5 : Runs (.wstore "reach" (Code.wv "v_dst") (Code.wl 1)) s4 s5 := by
        have hlt : s4.w "v_dst" < s4.wlen "reach" := by
          simp [s4, s3, s2, s1, State.charge, State.setW, State.setV, gm.len_reach, hv_lt]
        exact Runs.wstore (evalW_var s4 "v_dst") (evalW_lit hcap1) hlt
      have h6 : Runs (.vstore "dist" (Code.wv "v_dst") (Code.vv "cand_d")) s5 s6 := by
        have hlt : s5.w "v_dst" < s5.vlen "dist" := by
          simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.setV, State.storeW, gm.len_dist, hv_lt]
        exact Runs.vstore (evalW_var s5 "v_dst") (evalV_var s5 "cand_d") hlt
      have h7 : Runs (.wset "v_ins" (Code.wv "v_dst")) s6 s7 := Runs.wset (evalW_var s6 "v_dst")
      have h8 : Runs (.vset "k_ins" (Code.vv "cand_d")) s7 s8 := Runs.vset (evalV_var s7 "cand_d")
      have hgm8 : GraphMem G s8 :=
        gm.frame rfl
          (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
          (fun _ => rfl) (fun _ => rfl)
          (fun a ha i => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> rfl)
          (fun _ => rfl)
      obtain ⟨s_ins, hrun_ins, gm_ins, hi_ins, hnf_ins, hdeg_ins, hcost_ins, hframe_ins⟩ :=
        run_insert (st0 := st) (st := s8) (F := F) (v := v) (k := cand)
          hgm8 hi
          (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
          (fun a ha i => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
          (fun _ => rfl)
          (fun z hz => by
            refine ⟨?_, ?_⟩
            · simp [s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV,
                State.storeW, State.storeV, Fin.val_ne_of_ne hz]
            · simp [s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV,
                State.storeW, State.storeV, Fin.val_ne_of_ne hz])
          hv_reach hv_set
          (by simp [s8, s7, s6, s5, State.charge, State.setW, State.setV, State.storeW, State.storeV])
          (by simp [s8, s7, s6, State.charge, State.setW, State.setV, State.storeV])
          rfl rfl hnf_lt
      let F' : List HTree := F ++ [.node (s8.w "nextFree") []]
      have he_ins : s_ins.w "e" = e.val :=
        (hframe_ins.w_static "e" (by simp)).trans he_eq
      have ⟨hadv, gm', hi', hdeg'⟩ := step_advance_e gm_ins hi_ins (e := e) he_ins
      let s' := (s_ins.setW "e" (s_ins.wa "enext" e.val)).charge 1
      have hrun : Runs Code.stmtRelaxEdge st s' :=
        Runs.seq h1 (Runs.seq (Runs.ite_false (by simpa [hv_set] using htest_set)
          (Runs.seq h3 (Runs.ite_false (by simpa [hv_reach] using htest_reach)
            (Runs.seq h5 (Runs.seq h6 (Runs.seq h7 (Runs.seq h8 hrun_ins))))))) hadv)
      have hreach_eq : ∀ i, s'.wa "reach" i = if i = v.val then 1 else st.wa "reach" i := fun i => by
        have h1' : s'.wa "reach" i = s8.wa "reach" i := hframe_ins.wa_static "reach" (by simp) i
        rw [h1']
        simp [s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV, State.storeW, State.storeV]
      have hdist_eq : ∀ i, s'.va "dist" i = if i = v.val then cand else st.va "dist" i := fun i => by
        have h1' : s'.va "dist" i = s8.va "dist" i := hframe_ins.va_static "dist" (by simp) i
        rw [h1']
        simp [s8, s7, s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.setV, State.storeW, State.storeV]
      have hlabel_v : memLabels G s' v = (cand : ℝ≥0∞) := by
        rw [memLabels_of_reach_ne_zero (by rw [hreach_eq, ite_eq_left rfl]; decide),
          hdist_eq, ite_eq_left rfl]
      have hlabel_other : ∀ z : Fin G.n, z ≠ v → memLabels G s' z = memLabels G st z := fun z hz =>
        memLabels_congr (by rw [hreach_eq, ite_eq_right (Fin.val_ne_of_ne hz)])
          (by rw [hdist_eq, ite_eq_right (Fin.val_ne_of_ne hz)])
      refine ⟨s', F', hrun, gm', hi', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change s_ins.wa "enext" e.val = st.wa "enext" e.val
        exact hframe_ins.wa_static "enext" (by simp) e.val
      · exact hframe_ins.v_static "du" (by simp)
      · intro i; exact hframe_ins.wa_static "enext" (by simp) i
      · intro i; exact hframe_ins.wa_static "settled" (by simp) i
      · rw [hreach_eq, ite_eq_right (Fin.val_ne_of_ne (Ne.symm hvu))]
      · rw [hdist_eq, ite_eq_right (Fin.val_ne_of_ne (Ne.symm hvu))]
      · intro z
        by_cases hzv : z = v
        · subst hzv; rw [memLabels_of_reach_zero hv_reach]; exact le_top
        · rw [hlabel_other z hzv]
      · intro z
        by_cases hzv : z = v
        · subst hzv; rw [hlabel_v]; exact htri
        · rw [hlabel_other z hzv]; exact hvalid z
      · rw [hlabel_v, hlabel_u]; simp [cand, ENNReal.coe_add]
      · have hcard : (reachedSet G s').card = (reachedSet G st).card + 1 :=
          reachedSet_card_insert hv_reach
            (by rw [hreach_eq, ite_eq_left rfl]; decide)
            (fun z hz => by rw [hreach_eq, ite_eq_right (Fin.val_ne_of_ne hz)])
        have hnf_s' : s'.w "nextFree" = s_ins.w "nextFree" := rfl
        have hnf_s8 : s8.w "nextFree" = st.w "nextFree" := rfl
        rw [hcard, hnf_s', hnf_ins, hnf_s8]; omega
      · have hcost_s' : s'.cost = s_ins.cost + 1 := rfl
        have hcost_s8 : s8.cost = st.cost + 8 := rfl
        have hlen_F' : F'.length = F.length + 1 := by simp [F']
        rw [hdeg', hdeg_ins, hlen_F', hcost_s']
        omega
      · intro r hr
        have hr_mem : r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "u_min", "e", "v_dst"] : List String) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto
        have hne_e : r ≠ "e" := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1' : s'.w r = s_ins.w r := by simp [s', State.charge, State.setW, hne_e]
        have h2' : s8.w r = st.w r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        exact h1'.trans ((hframe_ins.w_static r hr_mem).trans h2')

/-! ### Edge-relaxation loop (`while (e < m) stmtRelaxEdge`) -/

theorem run_relaxLoop {G : Graph} {s u : Fin G.n} {st : Memory} {F : List HTree}
    {es : List (Fin G.m)} {processed : ℕ}
    (gm : GraphMem G st)
    (hi : HeapInv G st F)
    (hclosed_exact : ∀ v : Fin G.n, st.wa "settled" v.val ≠ 0 → memLabels G st v = G.dist s v)
    (hvalid : ∀ v : Fin G.n, G.dist s v ≤ memLabels G st v)
    (hu_settled : st.wa "settled" u.val ≠ 0)
    (hu_reach : st.wa "reach" u.val ≠ 0)
    (hdu : st.v "du" = st.va "dist" u.val)
    (he_rep : AdjListRep st G (st.w "e") es)
    (hes_src : ∀ e ∈ es, G.src e = u)
    (hnf_budget : st.w "nextFree" ≤ (reachedSet G st).card + processed)
    (hproc_bound : processed + es.length ≤ G.m) :
    ∃ (st' : Memory) (F' : List HTree),
      Runs (Stmt.while (Code.wv "e" <ʷ Code.wv "m") Code.stmtRelaxEdge) st st' ∧
      GraphMem G st' ∧
      HeapInv G st' F' ∧
      (∀ i, st'.wa "settled" i = st.wa "settled" i) ∧
      (∀ v : Fin G.n, memLabels G st' v ≤ memLabels G st v) ∧
      (∀ v : Fin G.n, G.dist s v ≤ memLabels G st' v) ∧
      (∀ e ∈ es, memLabels G st' (G.dst e) ≤ memLabels G st u + (G.w e : ℝ≥0∞)) ∧
      st'.w "nextFree" ≤ (reachedSet G st').card + (processed + es.length) ∧
      st'.cost + 45 * (F'.length + forestHollowDeg st' F') ≤
        st.cost + 45 * (F.length + forestHollowDeg st F) + 200 * es.length + 5 ∧
      (∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE"] : List String),
        st'.w r = st.w r) := by
  induction es generalizing st F processed with
  | nil =>
    have hcap1 : 1 < st.cap := by have := gm.cap_bounds; omega
    have he_m : st.w "e" = G.m := he_rep
    have htest : evalW st (Code.wv "e" <ʷ Code.wv "m") = some 0 := by
      have hlt := evalW_lt (evalW_var st "e") (evalW_var st "m") hcap1
      simpa [Code.wv, he_m, gm.w_m] using hlt
    have ⟨hi', hdeg'⟩ := heapInv_charge hi 1
    refine ⟨st.charge 1, F, Runs.while_stop htest, graphMem_charge gm 1, hi',
      fun _ => rfl, fun _ => le_rfl, hvalid, fun _ h => by simp at h, ?_, ?_, fun _ _ => rfl⟩
    · exact hnf_budget
    · rw [hdeg']; simp only [State.charge, List.length_nil]; omega
  | cons e rest ih =>
    rcases he_rep with ⟨he_eq, hrest_rep⟩
    have hcap1 : 1 < st.cap := by have := gm.cap_bounds; omega
    have htest : evalW st (Code.wv "e" <ʷ Code.wv "m") = some 1 := by
      have hlt := evalW_lt (evalW_var st "e") (evalW_var st "m") hcap1
      simpa [Code.wv, he_eq, gm.w_m, e.isLt] using hlt
    have ⟨hi_c, hdeg_c⟩ := heapInv_charge hi 1
    obtain ⟨s1, F1, hstep, gm1, hi1, he1, hdu1, henext1, hset1, hru1, hdistu1,
        hdec1, hval1, hrel_e, hnf1, hpot1, hstat1⟩ :=
      run_relaxEdge (st := st.charge 1) (F := F) (e := e) (processed := processed)
        (graphMem_charge gm 1) hi_c hclosed_exact hvalid hu_settled hu_reach hdu
        he_eq (hes_src e (by simp)) hnf_budget (by simp only [List.length_cons] at hproc_bound; omega)
    have hclosed1 : ∀ v : Fin G.n, s1.wa "settled" v.val ≠ 0 → memLabels G s1 v = G.dist s v := by
      intro v hv
      have hv0 : st.wa "settled" v.val ≠ 0 := by
        rw [hset1 v.val] at hv
        exact hv
      exact le_antisymm ((hdec1 v).trans_eq (hclosed_exact v hv0)) (hval1 v)
    have hlabel_u1 : memLabels G s1 u = memLabels G st u :=
      memLabels_congr hru1 hdistu1
    have hrep1 : AdjListRep s1 G (s1.w "e") rest := by
      rw [he1]
      exact adjListRep_congr hrest_rep henext1
    obtain ⟨st', F', hloop, gm', hi', hset', hdec', hval', hrel_rest, hnf', hpot', hstat'⟩ :=
      ih gm1 hi1 hclosed1 hval1 (by rw [hset1]; exact hu_settled) (by rw [hru1]; exact hu_reach)
        (by rw [hdu1, hdistu1]; exact hdu) hrep1
        (fun e' he' => hes_src e' (List.mem_cons_of_mem e he'))
        hnf1 (by simp only [List.length_cons] at hproc_bound; omega)
    refine ⟨st', F', Runs.while_step htest (by decide) hstep hloop, gm', hi',
      fun i => (hset' i).trans (hset1 i),
      fun v => (hdec' v).trans (hdec1 v),
      hval', ?_, ?_, ?_, fun r hr => (hstat' r hr).trans (hstat1 r hr)⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'r
      · exact (hdec' (G.dst e')).trans hrel_e
      · rw [← hlabel_u1]; exact hrel_rest e' he'r
    · simp only [List.length_cons]
      omega
    · have hcost_c : (st.charge 1).cost = st.cost + 1 := rfl
      rw [hdeg_c, hcost_c] at hpot1
      simp only [List.length_cons]
      omega

end HollowSSSP
