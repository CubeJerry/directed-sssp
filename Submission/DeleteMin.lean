import Submission.DeleteMinDestroy

/-!
Complete specification and amortized cost theorem for `Code.stmtDeleteMin`,
combining the 5-instruction preamble with `run_drainRoots`, `run_destroyHollow`,
and `run_rebuildRoots`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped NNReal

theorem run_deleteMin {G : Graph} {st : Memory} {F : List HTree}
    (gm : GraphMem G st)
    (hi : HeapInv G st F)
    (hne : st.w "minIdx" ≠ st.w "NONE") :
    ∃ (st' : Memory) (F' : List HTree) (u : Fin G.n),
      Runs stmtDeleteMin st st' ∧
      GraphMem G st' ∧
      st'.w "u_min" = u.val ∧
      Eligible G st u ∧
      (∀ v : Fin G.n, Eligible G st v → st.va "dist" u.val ≤ st.va "dist" v.val) ∧
      HeapInv G (st'.storeW "settled" u.val 1) F' ∧
      st'.w "nextFree" = st.w "nextFree" ∧
      st'.cost + 45 * (F'.length + forestHollowDeg st' F') ≤
        st.cost + 45 * (F.length + forestHollowDeg st F) + 90 * st.w "maxRankCap" + 20 ∧
      (∀ a ∈ (["reach", "settled"] : List String), ∀ i, st'.wa a i = st.wa a i) ∧
      (∀ a i, st'.va a i = st.va a i) ∧
      (∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "nextFree"] : List String),
        st'.w r = st.w r) := by
  have hcap := gm.cap_bounds
  have hc1 : 1 < st.cap := by omega
  obtain ⟨hmin_lt, t_min, u, ht_min, hroot_min, hitem_min, hel_u, hpos_u, hkey_u, hglobal_min⟩ :=
    hi.min_is_global_min gm hne
  have hmin_lt_node : st.w "minIdx" < st.w "nodeCap" := by
    have := hi.nextFree_le; rw [gm.w_nodeCap]; omega
  have hu_lt_pos : u.val < st.wlen "pos" := by rw [gm.len_pos]; exact u.isLt
  -- Preamble: 5 statements
  let s1 := (st.setW "u_idx" (st.w "minIdx")).charge 1
  let s2 := (s1.setW "u_min" u.val).charge 1
  let s3 := (s2.storeW "item" (st.w "minIdx") (st.w "NONE")).charge 1
  let s4 := (s3.storeW "pos" u.val (st.w "NONE")).charge 1
  let s5 := (s4.setW "Llen" 0).charge 1
  have hs1 : Runs (Stmt.wset "u_idx" (wv "minIdx")) st s1 := Runs.wset (evalW_var st "minIdx")
  have hs2 : Runs (Stmt.wset "u_min" (wld "item" (wv "u_idx"))) s1 s2 :=
    Runs.wset (by
      have hld := evalW_load (s := s1) (arr := "item") (evalW_var s1 "u_idx")
        (by show s1.w "u_idx" < st.wlen "item"
            simp [s1, State.charge, State.setW, gm.len_item, ← gm.w_nodeCap, hmin_lt_node])
      simpa [wld, wv, s1, State.charge, State.setW, hitem_min] using hld)
  have hs3 : Runs (Stmt.wstore "item" (wv "u_idx") (wv "NONE")) s2 s3 :=
    Runs.wstore (by simp [s2, s1, wv, State.charge, State.setW])
      (by simp [s2, s1, wv, State.charge, State.setW])
      (by show st.w "minIdx" < st.wlen "item"; rw [gm.len_item, ← gm.w_nodeCap]; exact hmin_lt_node)
  have hs4 : Runs (Stmt.wstore "pos" (wv "u_min") (wv "NONE")) s3 s4 :=
    Runs.wstore (by simp [s3, s2, wv, State.charge, State.setW, State.storeW])
      (by simp [s3, s2, s1, wv, State.charge, State.setW, State.storeW])
      (by show u.val < st.wlen "pos"; exact hu_lt_pos)
  have hs5 : Runs (Stmt.wset "Llen" (wl 0)) s4 s5 :=
    Runs.wset (evalW_lit (by show 0 < st.cap; omega))
  have hs5_gm : GraphMem G s5 :=
    gm.frame rfl
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW])
      (fun _ => rfl) (fun _ => rfl)
      (fun a ha i => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW])
      (fun _ => rfl)
  -- `HTree.Valid` preserved for all `t ∈ F` in `s5`, and `forestHollowDeg` increases by `< maxRankCap`
  obtain ⟨preF, postF, hF_eq⟩ := List.append_of_mem ht_min
  have hperm_F : F.Perm (t_min :: (preF ++ postF)) := by rw [hF_eq]; exact List.perm_middle
  have hnd_Fsplit : (t_min.nodes ++ forestNodes (preF ++ postF)).Nodup := by
    have hp : (forestNodes F).Perm (forestNodes (t_min :: (preF ++ postF))) :=
      hperm_F.flatMap (fun _ _ => List.Perm.refl _)
    simpa [forestNodes_cons] using hi.nodup.perm hp
  have ht_min_nd : t_min.nodes.Nodup := (List.nodup_append.mp hnd_Fsplit).1
  have hmin_not_other : ∀ t ∈ F, t ≠ t_min → ∀ x ∈ t.nodes, x ≠ st.w "minIdx" := by
    intro t ht hne_t x hx heq
    subst heq
    have ht_rest : t ∈ preF ++ postF := by
      rcases List.mem_cons.mp (hperm_F.subset ht) with rfl | h1
      · exact (hne_t rfl).elim
      · exact h1
    exact (List.nodup_append.mp hnd_Fsplit).2.2 t_min.root t_min.root_mem_nodes
      (st.w "minIdx") (List.mem_flatMap.mpr ⟨t, ht_rest, hx⟩) hroot_min
  have hs5_valid : ∀ t ∈ F, HTree.Valid s5 true t := by
    intro t ht
    by_cases hteq : t = t_min
    · subst hteq
      cases t with
      | node id cs =>
        have hid_eq : id = st.w "minIdx" := hroot_min
        have hv0 := hi.trees_valid (.node id cs) ht
        simp only [HTree.Valid] at hv0 ⊢
        rcases hv0 with ⟨hid_lt, hisR, hcl, hkey, hrk, hcs⟩
        simp only [HTree.nodes, List.nodup_cons] at ht_min_nd
        have hfull0 : st.wa "item" id ≠ st.w "NONE" := hi.roots_full (.node id cs) ht
        split_ifs at hrk
        refine ⟨hid_lt, hisR, hcl.congr rfl le_rfl (fun _ _ => rfl), hkey, ?_, ?_⟩
        · have hhol_s5 : s5.wa "item" id = s5.w "NONE" := by
            simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hid_eq]
          split_ifs
          · exact False.elim (by contradiction)
          · exact Or.inl hrk
        · intro c hc
          have hnd_c : c.nodes.Nodup := (List.nodup_flatMap.mp ht_min_nd.2).1 c hc
          exact (hcs c hc).congr hnd_c rfl le_rfl (fun _ _ => rfl)
            (fun x hx => by
              have hne_x : x ≠ st.w "minIdx" := by
                intro heq; rw [← hid_eq] at heq; subst heq
                exact ht_min_nd.1 (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
              simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x])
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    · exact (hi.trees_valid t ht).congr ((List.nodup_flatMap.mp hi.nodup).1 t ht) rfl le_rfl
        (fun _ _ => rfl)
        (fun x hx => by
          have hne_x := hmin_not_other t ht hteq x hx
          simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hs5_hdeg : forestHollowDeg s5 F ≤ forestHollowDeg st F + st.w "maxRankCap" := by
    have hp_s5 := (hperm_F.map (HTree.hollowDeg s5)).sum_eq
    have hp_st := (hperm_F.map (HTree.hollowDeg st)).sum_eq
    simp only [forestHollowDeg] at hp_s5 hp_st ⊢
    rw [hp_s5, hp_st, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hrest_eq : ((preF ++ postF).map (HTree.hollowDeg s5)).sum =
        ((preF ++ postF).map (HTree.hollowDeg st)).sum := by
      congr 1
      refine List.map_congr_left fun t ht => HTree.hollowDeg_congr rfl fun x hx => ?_
      have hne_x : x ≠ st.w "minIdx" := by
        intro heq; subst heq
        exact (List.nodup_append.mp hnd_Fsplit).2.2 t_min.root t_min.root_mem_nodes
          (st.w "minIdx") (List.mem_flatMap.mpr ⟨t, ht, hx⟩) hroot_min
      simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x]
    rw [hrest_eq]
    have ht_min_bound : HTree.hollowDeg s5 t_min ≤ HTree.hollowDeg st t_min + st.w "maxRankCap" := by
      have hv_min := hi.trees_valid t_min ht_min
      have hsz_min : t_min.size ≤ G.n + G.m := (hi.tree_size_le_nextFree ht_min).trans hi.nextFree_le
      have hrk_lt : st.wa "rank" t_min.root < st.w "maxRankCap" := by
        have h1 := hv_min.rank_le_two_log (N := G.n + G.m + 1) (by omega)
        rw [gm.w_maxRankCap]
        omega
      cases t_min with
      | node id cs =>
        have hid_eq : id = st.w "minIdx" := hroot_min
        simp only [HTree.nodes, List.nodup_cons] at ht_min_nd
        have hcs_le : cs.length ≤ st.wa "rank" id := hv_min.children_length_le_rank
        have hcs_eq : cs.map (HTree.hollowDeg s5) = cs.map (HTree.hollowDeg st) := by
          refine List.map_congr_left fun c hc => HTree.hollowDeg_congr rfl fun x hx => ?_
          have hne_x : x ≠ st.w "minIdx" := by
            intro heq; rw [← hid_eq] at heq; subst heq
            exact ht_min_nd.1 (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
          simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x]
        simp only [HTree.hollowDeg, hcs_eq]
        simp only [HTree.root_node] at hrk_lt
        split_ifs <;> omega
    omega
  -- Stage 1: `stmtDrainRoots`
  obtain ⟨st1, L1, A1, hdrain_run, hL1, hA1, hrl1, hperm1, hhd1, hL1_le, hcost1, hdf1⟩ :=
    run_drainRoots hs5_gm (by simpa [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW] using hi.nextFree_le)
      (by simpa [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW] using hi.rootsLen_eq)
      hi.roots_eq hs5_valid hi.nodup
      (by simp [s5, State.charge, State.setW])
      (BucketsInv.empty (fun i hi' => hi.A_empty i (by simpa [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW] using hi')))
  -- Stage 2: `stmtDestroyHollow`
  have hst1_gm := hdf1.graphMem hs5_gm
  have hst1_nf : st1.w "nextFree" ≤ G.n + G.m := by
    rw [hdf1.w_static "nextFree" (by simp)]; exact hi.nextFree_le
  have hnd1 : (forestNodes L1 ++ forestNodes A1).Nodup := hi.nodup.perm hperm1.symm
  obtain ⟨st2, A2, hdest_run, _, hrl2_eq, hA2, hA2_sub, hA2_full, hcost2, hdf2⟩ :=
    run_destroyHollow hst1_gm hst1_nf hL1 hA1 hnd1
  -- Stage 3: `stmtRebuildRoots`
  have hst2_gm := hdf2.graphMem hst1_gm
  have hst2_nf : st2.w "nextFree" ≤ G.n + G.m := by
    rw [hdf2.w_static "nextFree" (by simp)]; exact hst1_nf
  obtain ⟨st3, F', hreb_run, hF'_perm, hF'_rlen, hF'_rt, hF'_valid, hF'_full, hF'_nd,
    hF'_A, hF'_min, hcost3, hdf3⟩ :=
    run_rebuildRoots hst2_gm hst2_nf (hrl2_eq.trans hrl1) hA2
  have hdf_all : DeleteLoopFrame s5 st3 := hdf1.trans (hdf2.trans hdf3)
  have hst3_gm : GraphMem G st3 := hdf_all.graphMem hs5_gm
  -- Key field equalities between `st3` and `st`
  have hw_eq : ∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "nextFree"] : List String),
      st3.w r = st.w r := by
    intro r hr
    have h1 := hdf_all.w_static r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
    rw [h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW]
  have hwa_rs : ∀ a ∈ (["reach", "settled"] : List String), ∀ i, st3.wa a i = st.wa a i := by
    intro a ha i
    have h1 := hdf_all.wa_static a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto) i
    rw [h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl <;> simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW]
  have hva_all : ∀ a i, st3.va a i = st.va a i := fun a i => hdf_all.va_eq a i
  have hitem_eq : ∀ x, st3.wa "item" x = if x = st.w "minIdx" then st.w "NONE" else st.wa "item" x := by
    intro x
    rw [hdf_all.wa_static "item" (by simp)]
    simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW]
  have hpos_eq : ∀ i, st3.wa "pos" i = if i = u.val then st.w "NONE" else st.wa "pos" i := by
    intro i
    rw [hdf_all.wa_static "pos" (by simp)]
    simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW]
  -- Assemble `HeapInv G (st3.storeW "settled" u.val 1) F'`
  let stFin := st3.storeW "settled" u.val 1
  have helig_iff : ∀ v : Fin G.n, Eligible G stFin v ↔ Eligible G st v ∧ v ≠ u := by
    intro v
    simp only [Eligible, stFin, State.storeW]
    rw [hwa_rs "reach" (by simp), hwa_rs "settled" (by simp)]
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      simp [hne, hvu]
  have hF'_sub_F : ∀ x ∈ forestNodes F', x ∈ forestNodes F := by
    intro x hx
    have h1 : x ∈ forestNodes A2 := (hF'_perm.flatMap (fun _ _ => List.Perm.refl _)).subset hx
    have h2 : x ∈ forestNodes L1 ++ forestNodes A1 := hA2_sub x h1
    exact hperm1.subset h2
  have hhi_fin : HeapInv G stFin F' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hF'_nd, ?_, ?_, ?_, ?_, ?_⟩
    · show st3.w "nextFree" ≤ G.n + G.m
      rw [hw_eq "nextFree" (by simp)]; exact hi.nextFree_le
    · exact hF'_rlen
    · exact hF'_rt
    · intro t ht
      exact (hF'_valid t ht).congr ((List.nodup_flatMap.mp hF'_nd).1 t ht) rfl le_rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl)
    · exact hF'_full
    · exact hF'_A
    · intro x hx
      by_cases hhol : stFin.wa "item" x = stFin.w "NONE"
      · exact Or.inl hhol
      · right
        have hnone3 : st3.w "NONE" = st.w "NONE" := hw_eq "NONE" (by simp)
        have hx_ne_min : x ≠ st.w "minIdx" := by
          intro heq
          apply hhol
          show st3.wa "item" x = st3.w "NONE"
          rw [hitem_eq, if_pos heq, hnone3]
        have hx_item : st3.wa "item" x = st.wa "item" x := by rw [hitem_eq, if_neg hx_ne_min]
        have hhol0 : st.wa "item" x ≠ st.w "NONE" := by
          intro h; apply hhol; show st3.wa "item" x = st3.w "NONE"; rw [hx_item, h, hnone3]
        rcases hi.node_item x (hF'_sub_F x hx) with h0 | ⟨v, hv_item, hv_el, hv_pos, hv_key⟩
        · exact (hhol0 h0).elim
        · have hv_ne_u : v ≠ u := by
            intro heq; subst heq
            exact hx_ne_min (hv_pos.symm.trans hpos_u)
          have hne_val : v.val ≠ u.val := fun h => hv_ne_u (Fin.ext h)
          refine ⟨v, ?_, (helig_iff v).mpr ⟨hv_el, hv_ne_u⟩, ?_, ?_⟩
          · show st3.wa "item" x = v.val; rw [hx_item, hv_item]
          · show st3.wa "pos" v.val = x; rw [hpos_eq, if_neg hne_val, hv_pos]
          · show st3.va "key" x = st3.va "dist" v.val; rw [hva_all, hva_all, hv_key]
    · intro v hv
      obtain ⟨hv_el, hv_ne_u⟩ := (helig_iff v).mp hv
      have hne_val : v.val ≠ u.val := fun h => hv_ne_u (Fin.ext h)
      obtain ⟨hp_mem, hp_item⟩ := hi.elig_pos v hv_el
      set p := st.wa "pos" v.val
      have hp_ne_min : p ≠ st.w "minIdx" := by
        intro heq
        have : v.val = u.val := by rw [← hp_item, heq, hitem_min]
        exact hne_val this
      have hp_item_s5 : s5.wa "item" p = v.val := by
        simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hp_ne_min, hp_item]
      have hp_item_st1 : st1.wa "item" p ≠ st1.w "NONE" := by
        rw [hdf1.wa_static "item" (by simp), hdf1.w_static "NONE" (by simp), hp_item_s5]
        have : s5.w "NONE" = G.n + G.m + 1 := by
          simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW, gm.w_NONE]
        have := v.isLt; omega
      have hp_in_LA : p ∈ forestNodes L1 ++ forestNodes A1 := hperm1.symm.subset hp_mem
      have hp_in_A2 : p ∈ forestNodes A2 := hA2_full p hp_in_LA hp_item_st1
      have hp_in_F' : p ∈ forestNodes F' := (hF'_perm.flatMap (fun _ _ => List.Perm.refl _)).symm.subset hp_in_A2
      have hpos_fin : stFin.wa "pos" v.val = p := by
        show st3.wa "pos" v.val = p; rw [hpos_eq, if_neg hne_val]
      refine ⟨hpos_fin ▸ hp_in_F', ?_⟩
      show st3.wa "item" (stFin.wa "pos" v.val) = v.val
      rw [hpos_fin, hitem_eq, if_neg hp_ne_min, hp_item]
    · intro v hv
      by_cases hvu : v = u
      · subst hvu
        show st3.wa "pos" v.val = st3.w "NONE"
        rw [hpos_eq, if_pos rfl, hw_eq "NONE" (by simp)]
      · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
        have hnot_el : ¬ Eligible G st v := fun h => hv ((helig_iff v).mpr ⟨h, hvu⟩)
        show st3.wa "pos" v.val = st3.w "NONE"
        rw [hpos_eq, if_neg hne_val, hi.not_elig_pos v hnot_el, hw_eq "NONE" (by simp)]
    · exact hF'_min
  -- Final assembly & amortized cost inequality
  refine ⟨st3, F', u,
    Runs.seq hs1 (Runs.seq hs2 (Runs.seq hs3 (Runs.seq hs4 (Runs.seq hs5
      (Runs.seq hdrain_run (Runs.seq hdest_run hreb_run)))))),
    hst3_gm,
    (hdf_all.w_static "u_min" (by simp)).trans (by simp [s5, s4, s3, s2, State.charge, State.setW, State.storeW]),
    hel_u, hglobal_min, hhi_fin, hw_eq "nextFree" (by simp), ?_, hwa_rs, hva_all, hw_eq⟩
  have hF'_len : F'.length = A2.length := hF'_perm.length_eq
  have hA2_le_max : A2.length ≤ st2.w "maxRankCap" := hA2.length_le_maxRankCap
  have hmax2 : st2.w "maxRankCap" = st.w "maxRankCap" := by
    rw [hdf2.w_static "maxRankCap" (by simp), hdf1.w_static "maxRankCap" (by simp)]
    simp [s5, s4, s3, s2, s1, State.charge, State.setW, State.storeW]
  have hhd_F'_A2 : forestHollowDeg st3 F' = forestHollowDeg st2 A2 := by
    have h1 := forestHollowDeg_congr (F := F') (hdf3.w_static "NONE" (by simp))
      (fun x _ => hdf3.wa_static "item" (by simp) x)
    rw [h1]
    exact (hF'_perm.map (HTree.hollowDeg st2)).sum_eq
  have hc_s5 : s5.cost = st.cost + 5 := rfl
  omega

end HollowSSSP
