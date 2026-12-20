import Submission.DeleteMinLoops

/-!
Stages 2 and 3 of `Code.stmtDeleteMin`:
- `run_destroyChildren` (`Code.stmtDestroyChildren`)
- `run_destroyHollow` (`Code.stmtDestroyHollow`)
- `run_rebuildRoots` (`Code.stmtRebuildRoots`)
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped NNReal

/-! ### Helper lemmas for forest sizes and stack bounds -/

theorem forestSize_append (F1 F2 : List HTree) :
    forestSize (F1 ++ F2) = forestSize F1 + forestSize F2 := by
  simp [forestSize, List.map_append, List.sum_append]

theorem forestHollowDeg_append (st : Memory) (F1 F2 : List HTree) :
    forestHollowDeg st (F1 ++ F2) = forestHollowDeg st F1 + forestHollowDeg st F2 := by
  simp [forestHollowDeg, List.map_append, List.sum_append]

theorem forestNodes_append (F1 F2 : List HTree) :
    forestNodes (F1 ++ F2) = forestNodes F1 ++ forestNodes F2 := by
  simp [forestNodes, List.flatMap_append]

theorem forestNodes_cons (t : HTree) (F : List HTree) :
    forestNodes (t :: F) = t.nodes ++ forestNodes F := by
  simp [forestNodes, List.flatMap_cons]

theorem StackInv.length_add_one_le_nextFree {G : Graph} {st : Memory} {L : List HTree} {c : HTree}
    {b : Bool} (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hL : StackInv st L) (hcv : HTree.Valid st b c)
    (hnd : (c.nodes ++ forestNodes L).Nodup) :
    L.length + 1 ≤ G.n + G.m := by
  have hlen : L.length + 1 ≤ (c.nodes ++ forestNodes L).length := by
    rw [List.length_append, HTree.length_nodes, length_forestNodes]
    have h1 := c.size_pos
    have h2 := HeapInv.length_le_forestSize L
    omega
  have hlt : ∀ u ∈ c.nodes ++ forestNodes L, u < st.w "nextFree" := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hcv.mem_lt h1
    · rw [forestNodes, List.mem_flatMap] at h2
      obtain ⟨t, ht, hut⟩ := h2
      obtain ⟨bt, hbt⟩ := hL.valid t ht
      exact hbt.mem_lt hut
  have hle := nodup_le_bound hnd hlt
  omega

theorem StackInv.charge {st : Memory} {L : List HTree} {k : ℕ}
    (hL : StackInv st L) (hnd : (forestNodes L).Nodup) : StackInv (st.charge k) L where
  len_eq := hL.len_eq
  entries := hL.entries
  valid t ht := by
    obtain ⟨b, hb⟩ := hL.valid t ht
    exact ⟨b, hb.congr ((List.nodup_flatMap.mp hnd).1 t ht) rfl le_rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
  hollow := hL.hollow

theorem BucketsInv.charge {st : Memory} {A : List HTree} {k : ℕ}
    (hA : BucketsInv st A) : BucketsInv (st.charge k) A where
  valid t ht := (hA.valid t ht).congr ((List.nodup_flatMap.mp hA.nodup).1 t ht) rfl le_rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  full := hA.full
  nodup := hA.nodup
  ranks_lt := hA.ranks_lt
  ranks_nodup := hA.ranks_nodup
  slots := hA.slots

theorem DeleteLoopFrame.charge {s t : Memory} {k : ℕ}
    (df : DeleteLoopFrame s t) : DeleteLoopFrame s (t.charge k) :=
  df.trans ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### Stage 2a: `stmtDestroyChildren` -/

theorem run_destroyChildren {G : Graph} {st : Memory} {h_id : ℕ}
    {cs L A : List HTree}
    (gm : GraphMem G st)
    (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hh_id : st.w "h_node" = h_id)
    (hh_lt : h_id < st.w "nodeCap")
    (hrep : HTree.ChildListRep st (st.wa "child" h_id) (cs.map HTree.root))
    (hcs_valid : ∀ c ∈ cs, HTree.Valid st false c)
    (hL : StackInv st L)
    (hA : BucketsInv st A)
    (hnd : (forestNodes cs ++ forestNodes L ++ forestNodes A).Nodup) :
    ∃ (st1 : Memory) (L1 A1 : List HTree),
      Runs stmtDestroyChildren st st1 ∧
      StackInv st1 L1 ∧
      BucketsInv st1 A1 ∧
      (forestNodes L1 ++ forestNodes A1).Perm (forestNodes cs ++ forestNodes L ++ forestNodes A) ∧
      forestHollowDeg st1 L1 + forestHollowDeg st1 A1 =
        forestHollowDeg st cs + forestHollowDeg st L + forestHollowDeg st A ∧
      L1.length ≤ L.length + cs.length ∧
      st1.cost + 16 * A1.length ≤ st.cost + 30 * cs.length + 16 * A.length + 5 ∧
      st1.w "rootsLen" = st.w "rootsLen" ∧
      DeleteLoopFrame st st1 := by
  let S0 : List ℕ := forestNodes cs ++ forestNodes L ++ forestNodes A
  have hsz_S0 : S0.length ≤ G.n + G.m := by
    refine (nodup_le_bound hnd ?_).trans hnf
    intro u hu
    simp only [List.mem_append, forestNodes, List.mem_flatMap] at hu
    rcases hu with (⟨c, hc, huc⟩ | ⟨t, ht, hut⟩) | ⟨t, ht, hut⟩
    · exact (hcs_valid c hc).mem_lt huc
    · obtain ⟨b, hb⟩ := hL.valid t ht; exact hb.mem_lt hut
    · exact (hA.valid t ht).mem_lt hut
  have hh_lt_child : h_id < st.wlen "child" := by rw [gm.len_child, ← gm.w_nodeCap]; exact hh_lt
  let st0 := (st.setW "c_node" (st.wa "child" h_id)).charge 1
  have hstep0 : Runs (Stmt.wset "c_node" (wld "child" (wv "h_node"))) st st0 :=
    Runs.wset (by
      have hld := evalW_load (s := st) (arr := "child") (evalW_var st "h_node") (by rw [hh_id]; exact hh_lt_child)
      simpa [wld, wv, hh_id] using hld)
  have hloop : ∀ (rem : List HTree) (cur : Memory) (Lcur Acur : List HTree),
      HTree.ChildListRep cur (cur.w "c_node") (rem.map HTree.root) →
      (∀ c ∈ rem, HTree.Valid cur false c) →
      StackInv cur Lcur →
      BucketsInv cur Acur →
      (forestNodes rem ++ forestNodes Lcur ++ forestNodes Acur).Perm S0 →
      forestHollowDeg cur rem + forestHollowDeg cur Lcur + forestHollowDeg cur Acur =
        forestHollowDeg st cs + forestHollowDeg st L + forestHollowDeg st A →
      DeleteLoopFrame st cur →
      ∃ (res : Memory) (L' A' : List HTree),
        Runs (Stmt.while (wv "c_node" <ʷ wv "NONE") (seqList [
          Stmt.wset "nxt" (wld "next" (wv "c_node")),
          Stmt.wstore "next" (wv "c_node") (wv "NONE"),
          Stmt.ite (wld "item" (wv "c_node") =ʷ wv "NONE")
            (seqList [
              Stmt.wstore "L" (wv "Llen") (wv "c_node"),
              Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)
            ])
            (seqList [
              Stmt.wstore "isRoot" (wv "c_node") (wl 1),
              Stmt.wset "x" (wv "c_node"),
              stmtRankedInsert
            ]),
          Stmt.wset "c_node" (wv "nxt")
        ])) cur res ∧
        StackInv res L' ∧
        BucketsInv res A' ∧
        (forestNodes L' ++ forestNodes A').Perm S0 ∧
        forestHollowDeg res L' + forestHollowDeg res A' =
          forestHollowDeg st cs + forestHollowDeg st L + forestHollowDeg st A ∧
        L'.length ≤ Lcur.length + rem.length ∧
        res.cost + 16 * A'.length ≤ cur.cost + 30 * rem.length + 16 * Acur.length + 1 ∧
        res.w "rootsLen" = cur.w "rootsLen" ∧
        DeleteLoopFrame st res := by
    intro rem
    induction rem with
    | nil =>
      intro cur Lcur Acur hcl _ hLc hAc hperm hhd hdf
      have cgm := hdf.graphMem gm
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hcn : cur.w "c_node" = cur.w "NONE" := hcl
      have hcond : evalW cur (wv "c_node" <ʷ wv "NONE") = some 0 := by
        change evalW cur (WExpr.lt (WExpr.var "c_node") (WExpr.var "NONE")) = some 0
        rw [evalW_lt (evalW_var cur "c_node") (evalW_var cur "NONE") hc1, hcn]; simp
      have hnd_L : (forestNodes Lcur).Nodup :=
        (List.nodup_append.mp (List.nodup_append.mp (hnd.perm hperm.symm)).1).2.1
      refine ⟨cur.charge 1, Lcur, Acur, Runs.while_stop hcond, hLc.charge hnd_L, hAc.charge,
        by simpa [forestNodes] using hperm,
        by
          have h1 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := Lcur) rfl (fun _ _ => rfl)
          have h2 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := Acur) rfl (fun _ _ => rfl)
          have hnil : forestHollowDeg cur [] = 0 := rfl
          omega,
        by simp, by simp [State.charge]; omega, rfl, hdf.charge⟩
    | cons c tail ih =>
      intro cur Lcur Acur hcl hrem_v hLc hAc hperm hhd hdf
      have cgm := hdf.graphMem gm
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have cnf : cur.w "nextFree" ≤ G.n + G.m := by rw [hdf.w_static "nextFree" (by simp)]; exact hnf
      simp only [List.map_cons, HTree.ChildListRep] at hcl
      rcases hcl with ⟨hcn_eq, hcn_lt_nf, htail_rep⟩
      have hcv : HTree.Valid cur false c := hrem_v c (by simp)
      have hc_lt_none : c.root < cur.w "NONE" := by rw [cgm.w_NONE]; omega
      have hc_lt_node : c.root < cur.w "nodeCap" := by rw [cgm.w_nodeCap]; omega
      have hcond : evalW cur (wv "c_node" <ʷ wv "NONE") = some 1 := by
        change evalW cur (WExpr.lt (WExpr.var "c_node") (WExpr.var "NONE")) = some 1
        rw [evalW_lt (evalW_var cur "c_node") (evalW_var cur "NONE") hc1, hcn_eq]
        simp [hc_lt_none]
      have hnd_all : ((c.nodes ++ forestNodes tail) ++ forestNodes Lcur ++ forestNodes Acur).Nodup := by
        simpa [forestNodes_cons] using hnd.perm hperm.symm
      have hc_not_tail : ∀ u ∈ forestNodes tail, u ≠ c.root := by
        intro u hu heq
        subst heq
        have hnd1 := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
        exact (List.nodup_append.mp hnd1).2.2 c.root c.root_mem_nodes c.root hu rfl
      have hc_not_L : ∀ u ∈ forestNodes Lcur, u ≠ c.root := by
        intro u hu heq
        subst heq
        have hnd1 := (List.nodup_append.mp hnd_all).1
        exact (List.nodup_append.mp hnd1).2.2 c.root (List.mem_append_left _ c.root_mem_nodes) c.root hu rfl
      have hc_not_A : ∀ u ∈ forestNodes Acur, u ≠ c.root := by
        intro u hu heq
        subst heq
        exact (List.nodup_append.mp hnd_all).2.2 c.root
          (List.mem_append_left _ (List.mem_append_left _ c.root_mem_nodes)) c.root hu rfl
      -- Step 1: `nxt := next[c_node]`
      let s1 := cur.charge 1
      let s2 := (s1.setW "nxt" (cur.wa "next" c.root)).charge 1
      have hs2 : Runs (Stmt.wset "nxt" (wld "next" (wv "c_node"))) s1 s2 :=
        Runs.wset (by
          have hld := evalW_load (s := s1) (arr := "next") (evalW_var s1 "c_node")
            (by show cur.w "c_node" < cur.wlen "next"; rw [hcn_eq, cgm.len_next, ← cgm.w_nodeCap]; exact hc_lt_node)
          simpa [wld, wv, s1, State.charge, hcn_eq] using hld)
      -- Step 2: `next[c_node] := NONE`
      let s3 := (s2.storeW "next" c.root (cur.w "NONE")).charge 1
      have hs3 : Runs (Stmt.wstore "next" (wv "c_node") (wv "NONE")) s2 s3 :=
        Runs.wstore (by simp [s2, s1, wv, State.charge, State.setW, hcn_eq])
          (by simp [s2, s1, wv, State.charge, State.setW])
          (by show c.root < cur.wlen "next"; rw [cgm.len_next, ← cgm.w_nodeCap]; exact hc_lt_node)
      have hs3_df : DeleteLoopFrame st s3 :=
        hdf.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
          fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s3, s2, s1, State.charge, State.setW, State.storeW],
          fun _ => rfl, fun _ _ => rfl,
          fun a ha i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s3, s2, s1, State.charge, State.setW, State.storeW]⟩
      have hnone_s3 : s3.w "NONE" = cur.w "NONE" := by simp [s3, s2, s1, State.charge, State.setW, State.storeW]
      have hnf_s3 : cur.w "nextFree" ≤ s3.w "nextFree" := by simp [s3, s2, s1, State.charge, State.setW, State.storeW]
      have hs3_cv : HTree.Valid s3 false c :=
        hcv.congr (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1
          hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun u _ hne => by simp [s3, s2, s1, State.charge, State.setW, State.storeW, hne])
      have hs3_tail_rep : HTree.ChildListRep s3 (cur.wa "next" c.root) (tail.map HTree.root) :=
        htail_rep.congr hnone_s3 hnf_s3 (fun x hx => by
          rw [List.mem_map] at hx
          obtain ⟨t, ht, rfl⟩ := hx
          have hne : t.root ≠ c.root := hc_not_tail t.root (List.mem_flatMap.mpr ⟨t, ht, t.root_mem_nodes⟩)
          simp [s3, s2, s1, State.charge, State.setW, State.storeW, hne])
      have hs3_tail_v : ∀ t ∈ tail, HTree.Valid s3 false t := fun t ht =>
        (hrem_v t (List.mem_cons_of_mem _ ht)).congr
          ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.1).1 t ht)
          hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun u hu _ => by
            have hne : u ≠ c.root := hc_not_tail u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
            simp [s3, s2, s1, State.charge, State.setW, State.storeW, hne])
      have hs3_L : StackInv s3 Lcur :=
        ⟨by simp [s3, s2, s1, State.charge, State.setW, State.storeW, hLc.len_eq],
         fun i hi => by simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hLc.entries i hi,
         fun t ht => by
           obtain ⟨b, hb⟩ := hLc.valid t ht
           exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1).1 t ht)
             hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
             (fun _ _ => rfl) (fun u hu _ => by
               have hne : u ≠ c.root := hc_not_L u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
               simp [s3, s2, s1, State.charge, State.setW, State.storeW, hne])⟩,
         fun t ht => by simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hLc.hollow t ht⟩
      have hs3_A : BucketsInv s3 Acur :=
        ⟨fun t ht => (hAc.valid t ht).congr ((List.nodup_flatMap.mp hAc.nodup).1 t ht)
           hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
           (fun _ _ => rfl) (fun u hu _ => by
             have hne : u ≠ c.root := hc_not_A u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
             simp [s3, s2, s1, State.charge, State.setW, State.storeW, hne]),
         fun t ht => by simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hAc.full t ht,
         hAc.nodup,
         fun t ht => by simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hAc.ranks_lt t ht,
         hAc.ranks_nodup,
         fun i hi => by
           have hi' : i < cur.w "maxRankCap" := by simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hi
           simpa [s3, s2, s1, State.charge, State.setW, State.storeW] using hAc.slots i hi'⟩
      -- Step 3: branch on `item[c_node] = NONE`
      have hitem_eval : evalW s3 (wld "item" (wv "c_node") =ʷ wv "NONE") =
          some (if cur.wa "item" c.root = cur.w "NONE" then 1 else 0) := by
        change evalW s3 (WExpr.eq (wld "item" (wv "c_node")) (WExpr.var "NONE")) = _
        have hld : evalW s3 (wld "item" (wv "c_node")) = some (cur.wa "item" c.root) := by
          rw [wld, wv, evalW_load (evalW_var s3 "c_node")
            (by show s3.w "c_node" < cur.wlen "item"
                simp [s3, s2, s1, State.charge, State.setW, State.storeW, hcn_eq, cgm.len_item, ← cgm.w_nodeCap, hc_lt_node])]
          simp [s3, s2, s1, State.charge, State.setW, State.storeW, hcn_eq]
        rw [evalW_eq hld (evalW_var s3 "NONE") hc1]
        simp [s3, s2, s1, State.charge, State.setW, State.storeW]
      have hbranch : ∃ (s4 : Memory) (L1 A1 : List HTree),
          Runs (Stmt.ite (wld "item" (wv "c_node") =ʷ wv "NONE")
            (seqList [Stmt.wstore "L" (wv "Llen") (wv "c_node"), Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)])
            (seqList [Stmt.wstore "isRoot" (wv "c_node") (wl 1), Stmt.wset "x" (wv "c_node"), stmtRankedInsert]))
            s3 s4 ∧
          s4.w "nxt" = cur.wa "next" c.root ∧
          HTree.ChildListRep s4 (cur.wa "next" c.root) (tail.map HTree.root) ∧
          (∀ t ∈ tail, HTree.Valid s4 false t) ∧
          StackInv s4 L1 ∧
          BucketsInv s4 A1 ∧
          (forestNodes tail ++ forestNodes L1 ++ forestNodes A1).Perm S0 ∧
          forestHollowDeg s4 tail + forestHollowDeg s4 L1 + forestHollowDeg s4 A1 =
            forestHollowDeg st cs + forestHollowDeg st L + forestHollowDeg st A ∧
          L1.length ≤ Lcur.length + 1 ∧
          s4.cost + 16 * A1.length ≤ s3.cost + 16 * Acur.length + 25 ∧
          s4.w "rootsLen" = cur.w "rootsLen" ∧
          DeleteLoopFrame st s4 := by
        by_cases hhol : cur.wa "item" c.root = cur.w "NONE"
        · -- Hollow child: push `c` onto `L`
          have hnd_cL : (c.nodes ++ forestNodes Lcur).Nodup := by
            have h1 := (List.nodup_append.mp hnd_all).1
            have hp : List.Perm ((c.nodes ++ forestNodes tail) ++ forestNodes Lcur)
                ((c.nodes ++ forestNodes Lcur) ++ forestNodes tail) := by
              rw [List.append_assoc, List.append_assoc]
              exact List.Perm.append_left _ List.perm_append_comm
            exact (List.nodup_append.mp (h1.perm hp)).1
          have hL_bound : Lcur.length + 1 ≤ G.n + G.m :=
            StackInv.length_add_one_le_nextFree cnf hLc hcv hnd_cL
          have hLlen_lt : Lcur.length < cur.wlen "L" := by rw [cgm.len_L]; omega
          have hLlen_cap : Lcur.length + 1 < cur.cap := by have := cgm.cap_bounds; omega
          let b0 := s3.charge 1
          let b1 := (b0.storeW "L" Lcur.length c.root).charge 1
          let b2 := (b1.setW "Llen" (Lcur.length + 1)).charge 1
          have hb1 : Runs (Stmt.wstore "L" (wv "Llen") (wv "c_node")) b0 b1 :=
            Runs.wstore (by simp [b0, s3, s2, s1, wv, State.charge, State.setW, State.storeW, hLc.len_eq])
              (by simp [b0, s3, s2, s1, wv, State.charge, State.setW, State.storeW, hcn_eq])
              (by show Lcur.length < cur.wlen "L"; exact hLlen_lt)
          have hb2 : Runs (Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)) b1 b2 :=
            Runs.wset (evalW_add (by simp [b1, b0, s3, s2, s1, wv, State.charge, State.setW, State.storeW, hLc.len_eq])
              (evalW_lit hc1) hLlen_cap)
          have hb2_df : DeleteLoopFrame st b2 :=
            hs3_df.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
              fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, State.charge, State.setW, State.storeW],
              fun _ => rfl, fun _ _ => rfl,
              fun a ha i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, State.charge, State.setW, State.storeW]⟩
          have hnone_b2 : b2.w "NONE" = s3.w "NONE" := by simp [b2, b1, b0, State.charge, State.setW, State.storeW]
          have hnf_b2 : s3.w "nextFree" ≤ b2.w "nextFree" := by simp [b2, b1, b0, State.charge, State.setW, State.storeW]
          refine ⟨b2, Lcur ++ [c], Acur,
            Runs.ite_true (c := wld "item" (wv "c_node") =ʷ wv "NONE")
              (by simpa [hhol] using hitem_eval) (by omega) (Runs.seq hb1 hb2),
            by simp [b2, b1, b0, s3, s2, State.charge, State.setW, State.storeW],
            hs3_tail_rep.congr hnone_b2 hnf_b2 (fun _ _ => rfl),
            fun t ht => (hs3_tail_v t ht).congr
              ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.1).1 t ht)
              hnone_b2 hnf_b2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
            ?_, ?_, ?_, ?_, by simp, by simp [b2, b1, b0, State.charge, State.setW, State.storeW]; omega,
            by simp [b2, b1, b0, s3, s2, s1, State.charge, State.setW, State.storeW], hb2_df⟩
          · refine ⟨by simp [b2, State.charge, State.setW], ?_, ?_, ?_⟩
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < Lcur.length
              · rw [List.getElem_append_left hlt]
                have hne : i ≠ Lcur.length := Nat.ne_of_lt hlt
                simpa [b2, b1, b0, State.charge, State.setW, State.storeW, hne] using hs3_L.entries i hlt
              · have heq : i = Lcur.length := by omega
                subst heq
                simp [b2, b1, State.charge, State.setW, State.storeW]
            · intro t ht
              simp only [List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · obtain ⟨b, hb⟩ := hs3_L.valid t h1
                exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1).1 t h1)
                  hnone_b2 hnf_b2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
              · exact ⟨false, hs3_cv.congr (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1
                  hnone_b2 hnf_b2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
            · intro t ht
              simp only [List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_L.hollow t h1
              · simpa [b2, b1, b0, s3, s2, s1, State.charge, State.setW, State.storeW] using hhol
          · refine ⟨fun t ht => (hs3_A.valid t ht).congr ((List.nodup_flatMap.mp hs3_A.nodup).1 t ht)
                hnone_b2 hnf_b2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
              fun t ht => by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.full t ht,
              hs3_A.nodup,
              fun t ht => by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.ranks_lt t ht,
              hs3_A.ranks_nodup,
              fun i hi => by
                have hi' : i < s3.w "maxRankCap" := by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hi
                simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.slots i hi'⟩
          · have hp : List.Perm (forestNodes tail ++ forestNodes (Lcur ++ [c]) ++ forestNodes Acur)
                ((c.nodes ++ forestNodes tail) ++ forestNodes Lcur ++ forestNodes Acur) := by
              refine List.Perm.append_right _ ?_
              have h1 : forestNodes (Lcur ++ [c]) = forestNodes Lcur ++ c.nodes := by
                simp [forestNodes_append, forestNodes_cons, forestNodes]
              rw [h1]
              have e1 : forestNodes tail ++ (forestNodes Lcur ++ c.nodes) =
                  (forestNodes tail ++ forestNodes Lcur) ++ c.nodes := by simp [List.append_assoc]
              have e2 : (c.nodes ++ forestNodes tail) ++ forestNodes Lcur =
                  c.nodes ++ (forestNodes tail ++ forestNodes Lcur) := by simp [List.append_assoc]
              rw [e1, e2]; exact List.perm_append_comm
            exact hp.trans (by simpa [forestNodes_cons] using hperm)
          · have hnone_b2c : b2.w "NONE" = cur.w "NONE" := hnone_b2.trans hnone_s3
            have h1 := forestHollowDeg_congr (F := tail) hnone_b2c (fun _ _ => rfl)
            have h2 := forestHollowDeg_congr (F := Lcur) hnone_b2c (fun _ _ => rfl)
            have h3 := forestHollowDeg_congr (F := Acur) hnone_b2c (fun _ _ => rfl)
            have h4 : HTree.hollowDeg b2 c = HTree.hollowDeg cur c := HTree.hollowDeg_congr hnone_b2c (fun _ _ => rfl)
            have h5 : forestHollowDeg b2 (Lcur ++ [c]) = forestHollowDeg b2 Lcur + HTree.hollowDeg b2 c := by
              rw [forestHollowDeg_append]; simp [forestHollowDeg]
            have hcons : forestHollowDeg cur (c :: tail) = HTree.hollowDeg cur c + forestHollowDeg cur tail := by
              simp [forestHollowDeg]
            omega
        · -- Full child: promote `isRoot[c_node] := 1`, set `x := c_node`, call `stmtRankedInsert`
          let b0 := s3.charge 1
          let b1 := (b0.storeW "isRoot" c.root 1).charge 1
          let b2 := (b1.setW "x" c.root).charge 1
          have hb1 : Runs (Stmt.wstore "isRoot" (wv "c_node") (wl 1)) b0 b1 :=
            Runs.wstore (by simp [b0, s3, s2, s1, wv, State.charge, State.setW, State.storeW, hcn_eq])
              (evalW_lit hc1)
              (by show c.root < cur.wlen "isRoot"; rw [cgm.len_isRoot, ← cgm.w_nodeCap]; exact hc_lt_node)
          have hb2 : Runs (Stmt.wset "x" (wv "c_node")) b1 b2 :=
            Runs.wset (by simp [b1, b0, s3, s2, s1, wv, State.charge, State.setW, State.storeW, hcn_eq])
          have hb2_df : DeleteLoopFrame st b2 :=
            hs3_df.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
              fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, State.charge, State.setW, State.storeW],
              fun _ => rfl, fun _ _ => rfl,
              fun a ha i => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, State.charge, State.setW, State.storeW]⟩
          have hb2_gm := hb2_df.graphMem gm
          have hb2_nf : b2.w "nextFree" ≤ G.n + G.m := by rw [hb2_df.w_static "nextFree" (by simp)]; exact hnf
          have hnone_b2 : b2.w "NONE" = s3.w "NONE" := by simp [b2, b1, b0, State.charge, State.setW, State.storeW]
          have hnf_b2 : s3.w "nextFree" ≤ b2.w "nextFree" := by simp [b2, b1, b0, State.charge, State.setW, State.storeW]
          have hp_rearr : List.Perm ((c.nodes ++ forestNodes tail) ++ forestNodes Lcur ++ forestNodes Acur)
              ((c.nodes ++ forestNodes Acur) ++ (forestNodes tail ++ forestNodes Lcur)) := by
            have e1 : (c.nodes ++ forestNodes tail) ++ forestNodes Lcur ++ forestNodes Acur =
                c.nodes ++ ((forestNodes tail ++ forestNodes Lcur) ++ forestNodes Acur) := by simp [List.append_assoc]
            have e2 : (c.nodes ++ forestNodes Acur) ++ (forestNodes tail ++ forestNodes Lcur) =
                c.nodes ++ (forestNodes Acur ++ (forestNodes tail ++ forestNodes Lcur)) := by simp [List.append_assoc]
            rw [e1, e2]
            exact List.Perm.append_left _ List.perm_append_comm
          have hnd_rearr := hnd_all.perm hp_rearr
          have hnd_cA : (c.nodes ++ forestNodes Acur).Nodup := (List.nodup_append.mp hnd_rearr).1
          have hdisj_cA : ∀ u ∈ forestNodes tail ++ forestNodes Lcur, u ∉ c.nodes ++ forestNodes Acur :=
            fun u hu hcA => (List.nodup_append.mp hnd_rearr).2.2 u hcA u hu rfl
          have hsz_cA : c.size + forestSize Acur ≤ G.n + G.m := by
            have hle : (c.nodes ++ forestNodes Acur).length ≤ S0.length := by
              have hlen_eq := (hp_rearr.symm.trans (by simpa [forestNodes_cons] using hperm)).length_eq
              rw [List.length_append] at hlen_eq; omega
            rw [List.length_append, HTree.length_nodes, length_forestNodes] at hle
            omega
          have hb2_cv : HTree.Valid b2 true c := by
            have hpr := hs3_cv.promote_root (List.nodup_append.mp hnd_cA).1
            exact hpr.congr (List.nodup_append.mp hnd_cA).1 hnone_b2 hnf_b2
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ _ => rfl)
          have hb2_A : BucketsInv b2 Acur :=
            ⟨fun t ht => (hs3_A.valid t ht).congr ((List.nodup_flatMap.mp hs3_A.nodup).1 t ht)
               hnone_b2 hnf_b2
               (fun u hu => by
                 have hne : u ≠ c.root := hc_not_A u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
                 simp [b2, b1, b0, State.charge, State.setW, State.storeW, hne])
               (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
             fun t ht => by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.full t ht,
             hs3_A.nodup,
             fun t ht => by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.ranks_lt t ht,
             hs3_A.ranks_nodup,
             fun i hi => by
               have hi' : i < s3.w "maxRankCap" := by simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hi
               simpa [b2, b1, b0, State.charge, State.setW, State.storeW] using hs3_A.slots i hi'⟩
          obtain ⟨s4, A1, k, hri_run, hA1_b, hk, hperm_A1, hhd_A1, hcost_ri, hrf_ri⟩ :=
            run_rankedInsert hb2_gm hb2_nf
              (by simp [b2, State.charge, State.setW])
              hb2_cv (by simpa [b2, b1, b0, s3, s2, s1, State.charge, State.setW, State.storeW] using hhol)
              hb2_A hnd_cA hsz_cA
          have hnone_s4 : s4.w "NONE" = s3.w "NONE" :=
            (hrf_ri.w_eq "NONE" (by simp)).trans hnone_b2
          have hnf_s4 : s3.w "nextFree" ≤ s4.w "nextFree" := by
            rw [hrf_ri.w_eq "nextFree" (by simp)]; exact hnf_b2
          have hs4_tail_rep : HTree.ChildListRep s4 (cur.wa "next" c.root) (tail.map HTree.root) :=
            hs3_tail_rep.congr hnone_s4 hnf_s4 (fun x hx => by
              rw [List.mem_map] at hx; obtain ⟨t, ht, rfl⟩ := hx
              have hout : t.root ∉ c.nodes ++ forestNodes Acur :=
                hdisj_cA t.root (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, t.root_mem_nodes⟩))
              exact hrf_ri.wa_outside "next" (by simp) t.root hout)
          have hs4_tail_v : ∀ t ∈ tail, HTree.Valid s4 false t := fun t ht => by
            have hout : ∀ u ∈ t.nodes, u ∉ c.nodes ++ forestNodes Acur := fun u hu =>
              hdisj_cA u (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hu⟩))
            exact (hs3_tail_v t ht).congr
              ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.1).1 t ht)
              hnone_s4 hnf_s4
              (fun u hu => (hrf_ri.wa_outside "isRoot" (by simp) u (hout u hu)).trans
                (by have hne : u ≠ c.root := hc_not_tail u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
                    simp [b2, b1, b0, State.charge, State.setW, State.storeW, hne]))
              (fun u _ => hrf_ri.wa_other "item" (by simp) u)
              (fun u _ => hrf_ri.va_eq "key" u)
              (fun u hu => hrf_ri.wa_outside "rank" (by simp) u (hout u hu))
              (fun u hu => hrf_ri.wa_outside "child" (by simp) u (hout u hu))
              (fun u hu _ => hrf_ri.wa_outside "next" (by simp) u (hout u hu))
          have hs4_L : StackInv s4 Lcur :=
            ⟨(hrf_ri.w_eq "Llen" (by simp)).trans (by simp [b2, b1, b0, State.charge, State.setW, State.storeW, hs3_L.len_eq]),
             fun i hi => by rw [hrf_ri.wa_other "L" (by simp)]; exact hs3_L.entries i hi,
             fun t ht => by
               obtain ⟨b, hb⟩ := hs3_L.valid t ht
               have hout : ∀ u ∈ t.nodes, u ∉ c.nodes ++ forestNodes Acur := fun u hu =>
                 hdisj_cA u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hu⟩))
               exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1).1 t ht)
                 hnone_s4 hnf_s4
                 (fun u hu => (hrf_ri.wa_outside "isRoot" (by simp) u (hout u hu)).trans
                   (by have hne : u ≠ c.root := hc_not_L u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
                       simp [b2, b1, b0, State.charge, State.setW, State.storeW, hne]))
                 (fun u _ => hrf_ri.wa_other "item" (by simp) u)
                 (fun u _ => hrf_ri.va_eq "key" u)
                 (fun u hu => hrf_ri.wa_outside "rank" (by simp) u (hout u hu))
                 (fun u hu => hrf_ri.wa_outside "child" (by simp) u (hout u hu))
                 (fun u hu _ => hrf_ri.wa_outside "next" (by simp) u (hout u hu))⟩,
             fun t ht => by
               rw [hrf_ri.wa_other "item" (by simp), hnone_s4]
               exact hs3_L.hollow t ht⟩
          refine ⟨s4, Lcur, A1,
            Runs.ite_false (c := wld "item" (wv "c_node") =ʷ wv "NONE")
              (by simpa [hhol] using hitem_eval) (Runs.seq hb1 (Runs.seq hb2 hri_run)),
            (hrf_ri.w_eq "nxt" (by simp)).trans (by simp [b2, b1, b0, s3, s2, State.charge, State.setW, State.storeW]),
            hs4_tail_rep, hs4_tail_v, hs4_L, hA1_b, ?_, ?_, by omega, ?_,
            (hrf_ri.w_eq "rootsLen" (by simp)).trans (by simp [b2, b1, b0, s3, s2, s1, State.charge, State.setW, State.storeW]),
            hb2_df.trans (DeleteLoopFrame.ofRanked hrf_ri)⟩
          · have hp1 : List.Perm (forestNodes tail ++ forestNodes Lcur ++ forestNodes A1)
                (forestNodes tail ++ forestNodes Lcur ++ (c.nodes ++ forestNodes Acur)) :=
              List.Perm.append_left _ hperm_A1
            exact (hp1.trans List.perm_append_comm).trans (hp_rearr.symm.trans (by simpa [forestNodes_cons] using hperm))
          · have hnone_s4c : s4.w "NONE" = cur.w "NONE" := hnone_s4.trans hnone_s3
            have h1 := forestHollowDeg_congr (F := tail) hnone_s4c (fun u _ => hrf_ri.wa_other "item" (by simp) u)
            have h2 := forestHollowDeg_congr (F := Lcur) hnone_s4c (fun u _ => hrf_ri.wa_other "item" (by simp) u)
            have h3 : HTree.hollowDeg b2 c = HTree.hollowDeg cur c :=
              HTree.hollowDeg_congr (hnone_b2.trans hnone_s3) (fun _ _ => rfl)
            have h4 := forestHollowDeg_congr (F := Acur) (hnone_b2.trans hnone_s3) (fun _ _ => rfl)
            have hcons : forestHollowDeg cur (c :: tail) = HTree.hollowDeg cur c + forestHollowDeg cur tail := by
              simp [forestHollowDeg]
            omega
          · have hc_b2 : b2.cost = s3.cost + 3 := rfl
            omega
      obtain ⟨s4, L1, A1, hs4_run, hs4_nxt, hs4_tail_rep, hs4_tail_v, hs4_L, hs4_A, hs4_perm, hs4_hd, hs4_Lle, hs4_cost, hs4_rl, hs4_df⟩ := hbranch
      -- Step 4: `c_node := nxt`
      let s5 := (s4.setW "c_node" (cur.wa "next" c.root)).charge 1
      have hs5 : Runs (Stmt.wset "c_node" (wv "nxt")) s4 s5 :=
        Runs.wset (by simp [wv, hs4_nxt])
      have hs5_df : DeleteLoopFrame st s5 :=
        hs4_df.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
          fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s5, State.charge, State.setW],
          fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      have hnone_s5 : s5.w "NONE" = s4.w "NONE" := by simp [s5, State.charge, State.setW]
      have hnf_s5 : s4.w "nextFree" ≤ s5.w "nextFree" := by simp [s5, State.charge, State.setW]
      have hnd_s4 : (forestNodes tail ++ forestNodes L1 ++ forestNodes A1).Nodup := hnd.perm hs4_perm.symm
      have hbody := Runs.seq hs2 (Runs.seq hs3 (Runs.seq hs4_run hs5))
      obtain ⟨res, L', A', hrec_run, hres_L, hres_A, hres_perm, hres_hd, hres_Lle, hres_cost, hres_rl, hres_df⟩ :=
        ih s5 L1 A1
          (by simpa [s5, State.charge, State.setW] using hs4_tail_rep.congr hnone_s5 hnf_s5 (fun _ _ => rfl))
          (fun t ht => (hs4_tail_v t ht).congr
            ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_s4).1).1).1 t ht)
            hnone_s5 hnf_s5 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
          ⟨by simp [s5, State.charge, State.setW, hs4_L.len_eq], hs4_L.entries,
            fun t ht => by
              obtain ⟨b, hb⟩ := hs4_L.valid t ht
              exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_s4).1).2.1).1 t ht)
                hnone_s5 hnf_s5 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
            fun t ht => by simpa [s5, State.charge, State.setW] using hs4_L.hollow t ht⟩
          ⟨fun t ht => (hs4_A.valid t ht).congr ((List.nodup_flatMap.mp hs4_A.nodup).1 t ht)
              hnone_s5 hnf_s5 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
            fun t ht => by simpa [s5, State.charge, State.setW] using hs4_A.full t ht,
            hs4_A.nodup,
            fun t ht => by simpa [s5, State.charge, State.setW] using hs4_A.ranks_lt t ht,
            hs4_A.ranks_nodup,
            fun i hi => by
              have hi' : i < s4.w "maxRankCap" := by simpa [s5, State.charge, State.setW] using hi
              simpa [s5, State.charge, State.setW] using hs4_A.slots i hi'⟩
          hs4_perm
          (by
            have h1 := forestHollowDeg_congr (F := tail) hnone_s5 (fun _ _ => rfl)
            have h2 := forestHollowDeg_congr (F := L1) hnone_s5 (fun _ _ => rfl)
            have h3 := forestHollowDeg_congr (F := A1) hnone_s5 (fun _ _ => rfl)
            omega)
          hs5_df
      refine ⟨res, L', A', Runs.while_step hcond (by omega) hbody hrec_run,
        hres_L, hres_A, hres_perm, hres_hd, by simp only [List.length_cons]; omega, ?_,
        hres_rl.trans (by simp [s5, State.charge, State.setW, hs4_rl]), hres_df⟩
      have hc1' : s1.cost = cur.cost + 1 := rfl
      have hc2' : s2.cost = s1.cost + 1 := rfl
      have hc3' : s3.cost = s2.cost + 1 := rfl
      have hc5' : s5.cost = s4.cost + 1 := rfl
      simp only [List.length_cons]
      omega
  -- Invoke `hloop` from `st0`
  have hst0_df : DeleteLoopFrame st st0 :=
    ⟨rfl, fun _ => rfl, fun _ => rfl,
     fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [st0, State.charge, State.setW],
     fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hnone0 : st0.w "NONE" = st.w "NONE" := by simp [st0, State.charge, State.setW]
  have hnf0 : st.w "nextFree" ≤ st0.w "nextFree" := by simp [st0, State.charge, State.setW]
  obtain ⟨st1, L1, A1, hloop_run, hL1, hA1, hperm1, hhd1, hL1_le, hcost1, hrl1, hdf1⟩ :=
    hloop cs st0 L A
      (by simpa [st0, State.charge, State.setW] using hrep.congr hnone0 hnf0 (fun _ _ => rfl))
      (fun c hc => (hcs_valid c hc).congr
        ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1 c hc)
        hnone0 hnf0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
      ⟨by simp [st0, State.charge, State.setW, hL.len_eq], hL.entries,
        fun t ht => by
          obtain ⟨b, hb⟩ := hL.valid t ht
          exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1).1 t ht)
            hnone0 hnf0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
        fun t ht => by simpa [st0, State.charge, State.setW] using hL.hollow t ht⟩
      ⟨fun t ht => (hA.valid t ht).congr ((List.nodup_flatMap.mp hA.nodup).1 t ht)
          hnone0 hnf0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
        fun t ht => by simpa [st0, State.charge, State.setW] using hA.full t ht,
        hA.nodup,
        fun t ht => by simpa [st0, State.charge, State.setW] using hA.ranks_lt t ht,
        hA.ranks_nodup,
        fun i hi => by
          have hi' : i < st.w "maxRankCap" := by simpa [st0, State.charge, State.setW] using hi
          simpa [st0, State.charge, State.setW] using hA.slots i hi'⟩
      (List.Perm.refl _)
      (by
        have h1 := forestHollowDeg_congr (F := cs) hnone0 (fun _ _ => rfl)
        have h2 := forestHollowDeg_congr (F := L) hnone0 (fun _ _ => rfl)
        have h3 := forestHollowDeg_congr (F := A) hnone0 (fun _ _ => rfl)
        omega)
      hst0_df
  refine ⟨st1, L1, A1, Runs.seq hstep0 hloop_run, hL1, hA1, hperm1, hhd1, hL1_le, ?_,
    hrl1.trans (by simp [st0, State.charge, State.setW]), hdf1⟩
  have hc0 : st0.cost = st.cost + 1 := rfl
  omega

/-! ### Stage 2b: `stmtDestroyHollow` -/

theorem run_destroyHollow {G : Graph} {st : Memory} {L A : List HTree}
    (gm : GraphMem G st)
    (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hL : StackInv st L)
    (hA : BucketsInv st A)
    (hnd : (forestNodes L ++ forestNodes A).Nodup) :
    ∃ (st2 : Memory) (A2 : List HTree),
      Runs stmtDestroyHollow st st2 ∧
      st2.w "Llen" = 0 ∧
      st2.w "rootsLen" = st.w "rootsLen" ∧
      BucketsInv st2 A2 ∧
      (∀ u ∈ forestNodes A2, u ∈ forestNodes L ++ forestNodes A) ∧
      (∀ u ∈ forestNodes L ++ forestNodes A, st.wa "item" u ≠ st.w "NONE" → u ∈ forestNodes A2) ∧
      st2.cost + 16 * A2.length + 45 * forestHollowDeg st2 A2 ≤
        st.cost + 16 * A.length + 10 * L.length +
          45 * (forestHollowDeg st L + forestHollowDeg st A) + 1 ∧
      DeleteLoopFrame st st2 := by
  have hmain : ∀ (M : ℕ) (cur : Memory) (Lc Ac : List HTree),
      forestSize Lc + forestSize Ac ≤ M →
      GraphMem G cur →
      cur.w "nextFree" ≤ G.n + G.m →
      StackInv cur Lc →
      BucketsInv cur Ac →
      (forestNodes Lc ++ forestNodes Ac).Nodup →
      ∃ (res : Memory) (A2 : List HTree),
        Runs stmtDestroyHollow cur res ∧
        res.w "Llen" = 0 ∧
        res.w "rootsLen" = cur.w "rootsLen" ∧
        BucketsInv res A2 ∧
        (∀ u ∈ forestNodes A2, u ∈ forestNodes Lc ++ forestNodes Ac) ∧
        (∀ u ∈ forestNodes Lc ++ forestNodes Ac, cur.wa "item" u ≠ cur.w "NONE" → u ∈ forestNodes A2) ∧
        res.cost + 16 * A2.length + 45 * forestHollowDeg res A2 ≤
          cur.cost + 16 * Ac.length + 10 * Lc.length +
            45 * (forestHollowDeg cur Lc + forestHollowDeg cur Ac) + 1 ∧
        DeleteLoopFrame cur res := by
    intro M
    induction M with
    | zero =>
      intro cur Lc Ac hsz cgm _ hLc hAc _
      have hLnil : Lc = [] := by
        cases Lc with
        | nil => rfl
        | cons t rest =>
          simp only [forestSize, List.map_cons, List.sum_cons] at hsz
          have := t.size_pos; omega
      subst hLnil
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hcond : evalW cur (wl 0 <ʷ wv "Llen") = some 0 := by
        change evalW cur (WExpr.lt (WExpr.lit 0) (WExpr.var "Llen")) = some 0
        rw [evalW_lt (evalW_lit (by omega)) (evalW_var cur "Llen") hc1, hLc.len_eq]; simp
      refine ⟨cur.charge 1, Ac, Runs.while_stop hcond,
        by simp [State.charge, hLc.len_eq], rfl, hAc.charge,
        fun u hu => by simpa [forestNodes] using hu,
        fun u hu _ => by simpa [forestNodes] using hu,
        by
          have h1 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := Ac) rfl (fun _ _ => rfl)
          have hnil : forestHollowDeg cur [] = 0 := rfl
          have hcost : (cur.charge 1).cost = cur.cost + 1 := rfl
          rw [h1, hnil, hcost]
          simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
          omega,
        (DeleteLoopFrame.refl cur).charge⟩
    | succ m ih =>
      intro cur Lc Ac hsz cgm cnf hLc hAc hndc
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      by_cases hLnil : Lc = []
      · subst hLnil
        have hcond : evalW cur (wl 0 <ʷ wv "Llen") = some 0 := by
          change evalW cur (WExpr.lt (WExpr.lit 0) (WExpr.var "Llen")) = some 0
          rw [evalW_lt (evalW_lit (by omega)) (evalW_var cur "Llen") hc1, hLc.len_eq]; simp
        refine ⟨cur.charge 1, Ac, Runs.while_stop hcond,
          by simp [State.charge, hLc.len_eq], rfl, hAc.charge,
          fun u hu => by simpa [forestNodes] using hu,
          fun u hu _ => by simpa [forestNodes] using hu,
          by
            have h1 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := Ac) rfl (fun _ _ => rfl)
            have hnil : forestHollowDeg cur [] = 0 := rfl
            have hcost : (cur.charge 1).cost = cur.cost + 1 := rfl
            rw [h1, hnil, hcost]
            simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
            omega,
          (DeleteLoopFrame.refl cur).charge⟩
      · -- Pop last element `h` from `Lc = Linit ++ [h]`
        have hLc_eq : Lc.dropLast ++ [Lc.getLast hLnil] = Lc := List.dropLast_append_getLast hLnil
        generalize hLinit_def : Lc.dropLast = Linit at hLc_eq
        generalize hh_def : Lc.getLast hLnil = h at hLc_eq
        rw [← hLc_eq] at hsz hLc hndc ⊢
        cases h with
        | node h_id cs =>
          have hL_pos : 0 < (Linit ++ [HTree.node h_id cs]).length := by simp
          have hcond : evalW cur (wl 0 <ʷ wv "Llen") = some 1 := by
            change evalW cur (WExpr.lt (WExpr.lit 0) (WExpr.var "Llen")) = some 1
            rw [evalW_lt (evalW_lit (by omega)) (evalW_var cur "Llen") hc1, hLc.len_eq]
            simp [hL_pos]
          have hLlen_eq : cur.w "Llen" = Linit.length + 1 := by simpa using hLc.len_eq
          have hh_mem : HTree.node h_id cs ∈ Linit ++ [HTree.node h_id cs] := by simp
          obtain ⟨hb_h, hh_valid⟩ := hLc.valid _ hh_mem
          have hh_hol : cur.wa "item" h_id = cur.w "NONE" := hLc.hollow _ hh_mem
          simp only [HTree.Valid] at hh_valid
          rcases hh_valid with ⟨hh_lt_nf, _, hh_cl, _, _, hh_cs_v⟩
          have hh_lt_node : h_id < cur.w "nodeCap" := by rw [cgm.w_nodeCap]; omega
          have hLinit_lt_L : Linit.length < cur.wlen "L" := by
            rw [cgm.len_L]
            have h1 : (Linit ++ [HTree.node h_id cs]).length ≤ (forestNodes (Linit ++ [HTree.node h_id cs])).length := by
              rw [length_forestNodes]; exact HeapInv.length_le_forestSize _
            have h2 : (forestNodes (Linit ++ [HTree.node h_id cs])).length ≤ cur.w "nextFree" :=
              nodup_le_bound (List.nodup_append.mp hndc).1 (fun u hu => by
                rw [forestNodes, List.mem_flatMap] at hu
                obtain ⟨t, ht, hut⟩ := hu
                obtain ⟨bt, hbt⟩ := hLc.valid t ht
                exact hbt.mem_lt hut)
            simp only [List.length_append, List.length_singleton] at h1
            omega
          have hL_top : cur.wa "L" Linit.length = h_id := by
            have := hLc.entries Linit.length (by simp)
            simpa using this
          -- Execute `Llen := Llen - 1; h_node := L[Llen]`
          let s1 := cur.charge 1
          let s2 := (s1.setW "Llen" Linit.length).charge 1
          let s3 := (s2.setW "h_node" h_id).charge 1
          have hs2 : Runs (Stmt.wset "Llen" (wv "Llen" -ʷ wl 1)) s1 s2 :=
            Runs.wset (by
              have hsub := evalW_sub (s := s1) (evalW_var s1 "Llen") (evalW_lit hc1)
              simpa [wv, wl, s1, State.charge, hLlen_eq] using hsub)
          have hs3 : Runs (Stmt.wset "h_node" (wld "L" (wv "Llen"))) s2 s3 :=
            Runs.wset (by
              have hld := evalW_load (s := s2) (arr := "L") (evalW_var s2 "Llen")
                (by show s2.w "Llen" < cur.wlen "L"; simp [s2, State.charge, State.setW, hLinit_lt_L])
              simpa [wld, wv, s2, s1, State.charge, State.setW, hL_top] using hld)
          have hs3_df : DeleteLoopFrame cur s3 :=
            ⟨rfl, fun _ => rfl, fun _ => rfl,
             fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s3, s2, s1, State.charge, State.setW],
             fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
          have hs3_gm := hs3_df.graphMem cgm
          have hnone_s3 : s3.w "NONE" = cur.w "NONE" := by simp [s3, s2, s1, State.charge, State.setW]
          have hnf_s3 : cur.w "nextFree" ≤ s3.w "nextFree" := by simp [s3, s2, s1, State.charge, State.setW]
          have hp_split : List.Perm (forestNodes (Linit ++ [HTree.node h_id cs]) ++ forestNodes Ac)
              (h_id :: (forestNodes cs ++ forestNodes Linit ++ forestNodes Ac)) := by
            have h1 : List.Perm (forestNodes Linit ++ (h_id :: forestNodes cs))
                ((h_id :: forestNodes cs) ++ forestNodes Linit) := List.perm_append_comm
            have h2 := List.Perm.append_right (forestNodes Ac) h1
            have h3 : forestNodes (Linit ++ [HTree.node h_id cs]) =
                forestNodes Linit ++ (h_id :: forestNodes cs) := by
              simp [forestNodes_append, forestNodes_cons, forestNodes, HTree.nodes]
            rw [h3]
            simpa [List.cons_append] using h2
          have hnd_split := hndc.perm hp_split
          have hnd_rest : (forestNodes cs ++ forestNodes Linit ++ forestNodes Ac).Nodup :=
            (List.nodup_cons.mp hnd_split).2
          have hs3_Linit : StackInv s3 Linit :=
            ⟨by simp [s3, s2, State.charge, State.setW],
             fun i hi => by
               have := hLc.entries i (by simp; omega)
               rw [List.getElem_append_left hi] at this
               simpa [s3, s2, s1, State.charge, State.setW] using this,
             fun t ht => by
               obtain ⟨b, hb⟩ := hLc.valid t (List.mem_append_left _ ht)
               exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_rest).1).2.1).1 t ht)
                 hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
             fun t ht => by simpa [s3, s2, s1, State.charge, State.setW] using hLc.hollow t (List.mem_append_left _ ht)⟩
          have hs3_A : BucketsInv s3 Ac :=
            ⟨fun t ht => (hAc.valid t ht).congr ((List.nodup_flatMap.mp hAc.nodup).1 t ht)
               hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
               (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
             fun t ht => by simpa [s3, s2, s1, State.charge, State.setW] using hAc.full t ht,
             hAc.nodup,
             fun t ht => by simpa [s3, s2, s1, State.charge, State.setW] using hAc.ranks_lt t ht,
             hAc.ranks_nodup,
             fun i hi => by
               have hi' : i < cur.w "maxRankCap" := by simpa [s3, s2, s1, State.charge, State.setW] using hi
               simpa [s3, s2, s1, State.charge, State.setW] using hAc.slots i hi'⟩
          -- Run `stmtDestroyChildren`
          obtain ⟨s4, L1, A1, hdc_run, hs4_L, hs4_A, hs4_perm, hs4_hd, hs4_Lle, hs4_cost, hs4_rl, hs4_df⟩ :=
            run_destroyChildren hs3_gm (by simpa [s3, s2, s1, State.charge, State.setW] using cnf)
              (by simp [s3, State.charge, State.setW])
              (by simpa [s3, s2, s1, State.charge, State.setW] using hh_lt_node)
              (hh_cl.congr hnone_s3 hnf_s3 (fun _ _ => rfl))
              (fun c hc => (hh_cs_v c hc).congr
                ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_rest).1).1).1 c hc)
                hnone_s3 hnf_s3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
              hs3_Linit hs3_A hnd_rest
          have hsz_next : forestSize L1 + forestSize A1 ≤ m := by
            have hl1 : (forestNodes L1 ++ forestNodes A1).length =
                (forestNodes cs ++ forestNodes Linit ++ forestNodes Ac).length := hs4_perm.length_eq
            have hl2 : (forestNodes (Linit ++ [HTree.node h_id cs]) ++ forestNodes Ac).length =
                (h_id :: (forestNodes cs ++ forestNodes Linit ++ forestNodes Ac)).length := hp_split.length_eq
            rw [List.length_append, length_forestNodes, length_forestNodes] at hl1 hl2
            rw [List.length_cons] at hl2
            omega
          have hnd_next : (forestNodes L1 ++ forestNodes A1).Nodup := hnd_rest.perm hs4_perm.symm
          have hs4_gm := hs4_df.graphMem hs3_gm
          have hs4_nf : s4.w "nextFree" ≤ G.n + G.m := by
            rw [hs4_df.w_static "nextFree" (by simp), hs3_df.w_static "nextFree" (by simp)]; exact cnf
          obtain ⟨res, A2, hrec_run, hres_L0, hres_rl, hres_A, hres_sub, hres_full, hres_cost, hres_df⟩ :=
            ih s4 L1 A1 hsz_next hs4_gm hs4_nf hs4_L hs4_A hnd_next
          have hcur_s4_df := hs3_df.trans hs4_df
          refine ⟨res, A2,
            Runs.while_step hcond (by omega) (Runs.seq hs2 (Runs.seq hs3 hdc_run)) hrec_run,
            hres_L0, hres_rl.trans (hs4_rl.trans (by simp [s3, s2, s1, State.charge, State.setW])),
            hres_A, ?_, ?_, ?_, hcur_s4_df.trans hres_df⟩
          · intro u hu
            have h1 : u ∈ forestNodes L1 ++ forestNodes A1 := hres_sub u hu
            have h2 : u ∈ forestNodes cs ++ forestNodes Linit ++ forestNodes Ac := hs4_perm.subset h1
            exact hp_split.symm.subset (List.mem_cons_of_mem _ h2)
          · intro u hu hne
            have h1 : u ∈ h_id :: (forestNodes cs ++ forestNodes Linit ++ forestNodes Ac) := hp_split.subset hu
            rcases List.mem_cons.mp h1 with rfl | h2
            · exact (hne hh_hol).elim
            · have h3 : u ∈ forestNodes L1 ++ forestNodes A1 := hs4_perm.symm.subset h2
              have hne_s4 : s4.wa "item" u ≠ s4.w "NONE" := by
                rw [hcur_s4_df.wa_static "item" (by simp), hcur_s4_df.w_static "NONE" (by simp)]; exact hne
              exact hres_full u h3 hne_s4
          · -- Amortized potential step: `Δ(cost + 16*A.len + 10*L.len + 45*(hdeg L + hdeg A)) ≤ 0`!
            have hhd_h : HTree.hollowDeg cur (HTree.node h_id cs) = cs.length + forestHollowDeg cur cs := by
              simp only [HTree.hollowDeg, hh_hol, ite_true, forestHollowDeg]
            have hhd_L : forestHollowDeg cur (Linit ++ [HTree.node h_id cs]) =
                forestHollowDeg cur Linit + cs.length + forestHollowDeg cur cs := by
              rw [forestHollowDeg_append]
              have h1 : forestHollowDeg cur [HTree.node h_id cs] = HTree.hollowDeg cur (HTree.node h_id cs) := by
                simp [forestHollowDeg]
              rw [h1, hhd_h]; omega
            have hhd_s3_cs := forestHollowDeg_congr (F := cs) hnone_s3 (fun _ _ => rfl)
            have hhd_s3_L := forestHollowDeg_congr (F := Linit) hnone_s3 (fun _ _ => rfl)
            have hhd_s3_A := forestHollowDeg_congr (F := Ac) hnone_s3 (fun _ _ => rfl)
            have hc1' : s1.cost = cur.cost + 1 := rfl
            have hc2' : s2.cost = s1.cost + 1 := rfl
            have hc3' : s3.cost = s2.cost + 1 := rfl
            simp only [List.length_append, List.length_singleton]
            omega
  exact hmain (forestSize L + forestSize A) st L A le_rfl gm hnf hL hA hnd

/-! ### Stage 3: `stmtRebuildRoots` -/

theorem run_rebuildRoots {G : Graph} {st : Memory} {A : List HTree}
    (gm : GraphMem G st)
    (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hrlen0 : st.w "rootsLen" = 0)
    (hA : BucketsInv st A) :
    ∃ (st3 : Memory) (F : List HTree),
      Runs stmtRebuildRoots st st3 ∧
      F.Perm A ∧
      st3.w "rootsLen" = F.length ∧
      (∀ (i : ℕ) (hi : i < F.length), st3.wa "roots" i = (F[i]).root) ∧
      (∀ t ∈ F, HTree.Valid st3 true t) ∧
      (∀ t ∈ F, st3.wa "item" t.root ≠ st3.w "NONE") ∧
      (forestNodes F).Nodup ∧
      (∀ i < st3.w "maxRankCap", st3.wa "A" i = st3.w "NONE") ∧
      ((F = [] ∧ st3.w "minIdx" = st3.w "NONE") ∨
        (∃ t ∈ F, t.root = st3.w "minIdx" ∧ ∀ t' ∈ F, st3.va "key" t.root ≤ st3.va "key" t'.root)) ∧
      st3.cost ≤ st.cost + 15 * st.w "maxRankCap" + 5 ∧
      DeleteLoopFrame st st3 := by
  have hcap := gm.cap_bounds
  have hc1 : 1 < st.cap := by omega
  have hmax_lt_cap : st.w "maxRankCap" < st.cap := by rw [gm.w_maxRankCap]; omega
  let st0 := (st.setW "minIdx" (st.w "NONE")).charge 1
  let st1 := (st0.setW "idx" 0).charge 1
  have hstep0 : Runs (Stmt.wset "minIdx" (wv "NONE")) st st0 := Runs.wset (evalW_var st "NONE")
  have hstep1 : Runs (Stmt.wset "idx" (wl 0)) st0 st1 := Runs.wset (evalW_lit (by show 0 < st.cap; omega))
  -- Main inductive loop over `k = maxRankCap - idx`
  have hloop : ∀ (k : ℕ) (cur : Memory) (done rem : List HTree),
      cur.w "idx" + k = cur.w "maxRankCap" →
      cur.w "rootsLen" = done.length →
      (∀ (i : ℕ) (hi : i < done.length), cur.wa "roots" i = (done[i]).root) →
      (done ++ rem).Perm A →
      BucketsInv cur rem →
      (∀ t ∈ rem, cur.w "idx" ≤ cur.wa "rank" t.root) →
      (∀ j < cur.w "idx", cur.wa "A" j = cur.w "NONE") →
      ((done = [] ∧ cur.w "minIdx" = cur.w "NONE") ∨
        (∃ t ∈ done, t.root = cur.w "minIdx" ∧ ∀ t' ∈ done, cur.va "key" t.root ≤ cur.va "key" t'.root)) →
      DeleteLoopFrame st cur →
      ∃ (res : Memory) (F : List HTree),
        Runs (Stmt.while (wv "idx" <ʷ wv "maxRankCap") (seqList [
          Stmt.wset "cand" (wld "A" (wv "idx")),
          Stmt.ite (wv "cand" <ʷ wv "NONE")
            (seqList [
              Stmt.wstore "A" (wv "idx") (wv "NONE"),
              Stmt.wstore "roots" (wv "rootsLen") (wv "cand"),
              Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1),
              Stmt.ite (wv "minIdx" =ʷ wv "NONE")
                (Stmt.wset "minIdx" (wv "cand"))
                (seqList [
                  Stmt.vle "cmp" (vld "key" (wv "cand")) (vld "key" (wv "minIdx")),
                  Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "cand")) Stmt.skip
                ])
            ])
            Stmt.skip,
          Stmt.wset "idx" (wv "idx" +ʷ wl 1)
        ])) cur res ∧
        F.Perm A ∧
        res.w "rootsLen" = F.length ∧
        (∀ (i : ℕ) (hi : i < F.length), res.wa "roots" i = (F[i]).root) ∧
        (∀ i < res.w "maxRankCap", res.wa "A" i = res.w "NONE") ∧
        ((F = [] ∧ res.w "minIdx" = res.w "NONE") ∨
          (∃ t ∈ F, t.root = res.w "minIdx" ∧ ∀ t' ∈ F, res.va "key" t.root ≤ res.va "key" t'.root)) ∧
        res.cost ≤ cur.cost + 15 * k + 1 ∧
        (∀ a ∈ (["isRoot", "rank", "child", "next"] : List String), ∀ i, res.wa a i = cur.wa a i) ∧
        DeleteLoopFrame st res := by
    intro k
    induction k with
    | zero =>
      intro cur done rem hk hrlen hrt hperm hrem hge hclear hmin hdf
      have cgm := hdf.graphMem gm
      have hc1' : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hidx_eq : cur.w "idx" = cur.w "maxRankCap" := by omega
      have hrem_nil : rem = [] := by
        cases rem with
        | nil => rfl
        | cons t _ =>
          have h1 := hge t (by simp)
          have h2 := hrem.ranks_lt t (by simp)
          omega
      subst hrem_nil
      have hcond : evalW cur (wv "idx" <ʷ wv "maxRankCap") = some 0 := by
        change evalW cur (WExpr.lt (WExpr.var "idx") (WExpr.var "maxRankCap")) = some 0
        rw [evalW_lt (evalW_var cur "idx") (evalW_var cur "maxRankCap") hc1', hidx_eq]; simp
      refine ⟨cur.charge 1, done, Runs.while_stop hcond,
        by simpa using hperm, hrlen, hrt,
        fun i hi => hclear i (by show i < cur.w "idx"; rw [hidx_eq]; exact hi), hmin,
        by simp [State.charge], fun _ _ _ => rfl, hdf.charge⟩
    | succ k' ih =>
      intro cur done rem hk hrlen hrt hperm hrem hge hclear hmin hdf
      have cgm := hdf.graphMem gm
      have hc1' : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have cnf : cur.w "nextFree" ≤ G.n + G.m := by rw [hdf.w_static "nextFree" (by simp)]; exact hnf
      have hidx_lt : cur.w "idx" < cur.w "maxRankCap" := by omega
      have hcond : evalW cur (wv "idx" <ʷ wv "maxRankCap") = some 1 := by
        change evalW cur (WExpr.lt (WExpr.var "idx") (WExpr.var "maxRankCap")) = some 1
        rw [evalW_lt (evalW_var cur "idx") (evalW_var cur "maxRankCap") hc1']; simp [hidx_lt]
      have hidx_lt_A : cur.w "idx" < cur.wlen "A" := by rw [cgm.len_A, ← cgm.w_maxRankCap]; exact hidx_lt
      let idx := cur.w "idx"
      let s1 := cur.charge 1
      let s2 := (s1.setW "cand" (cur.wa "A" idx)).charge 1
      have hs2 : Runs (Stmt.wset "cand" (wld "A" (wv "idx"))) s1 s2 :=
        Runs.wset (by
          have hld := evalW_load (s := s1) (arr := "A") (evalW_var s1 "idx") hidx_lt_A
          simpa [wld, wv, s1, State.charge, idx] using hld)
      -- Branch on whether bucket `A[idx]` is occupied
      have hbranch : ∃ (s3 : Memory) (done1 rem1 : List HTree),
          Runs (Stmt.ite (wv "cand" <ʷ wv "NONE")
            (seqList [
              Stmt.wstore "A" (wv "idx") (wv "NONE"),
              Stmt.wstore "roots" (wv "rootsLen") (wv "cand"),
              Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1),
              Stmt.ite (wv "minIdx" =ʷ wv "NONE")
                (Stmt.wset "minIdx" (wv "cand"))
                (seqList [
                  Stmt.vle "cmp" (vld "key" (wv "cand")) (vld "key" (wv "minIdx")),
                  Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "cand")) Stmt.skip
                ])
            ])
            Stmt.skip) s2 s3 ∧
          s3.w "idx" = idx ∧
          s3.w "rootsLen" = done1.length ∧
          (∀ (i : ℕ) (hi : i < done1.length), s3.wa "roots" i = (done1[i]).root) ∧
          (done1 ++ rem1).Perm A ∧
          BucketsInv s3 rem1 ∧
          (∀ t ∈ rem1, idx + 1 ≤ s3.wa "rank" t.root) ∧
          (∀ j < idx + 1, s3.wa "A" j = s3.w "NONE") ∧
          ((done1 = [] ∧ s3.w "minIdx" = s3.w "NONE") ∨
            (∃ t ∈ done1, t.root = s3.w "minIdx" ∧ ∀ t' ∈ done1, s3.va "key" t.root ≤ s3.va "key" t'.root)) ∧
          s3.cost ≤ s2.cost + 11 ∧
          (∀ a ∈ (["isRoot", "rank", "child", "next"] : List String), ∀ i, s3.wa a i = cur.wa a i) ∧
          DeleteLoopFrame st s3 := by
        rcases hrem.slots idx hidx_lt with ⟨t, ht_mem, ht_rk, hA_eq⟩ | ⟨hno_t, hA_eq⟩
        · -- Occupied bucket `A[idx] = t.root`
          obtain ⟨pre, post, hrem_eq⟩ := List.append_of_mem ht_mem
          let rem1 := pre ++ post
          have ht_lt_nf : t.root < cur.w "nextFree" := (hrem.valid t ht_mem).mem_lt t.root_mem_nodes
          have ht_lt_none : t.root < cur.w "NONE" := by rw [cgm.w_NONE]; omega
          have ht_lt_key : t.root < cur.vlen "key" := by rw [cgm.len_key]; omega
          have hcand_cond : evalW s2 (wv "cand" <ʷ wv "NONE") = some 1 := by
            change evalW s2 (WExpr.lt (WExpr.var "cand") (WExpr.var "NONE")) = some 1
            rw [evalW_lt (evalW_var s2 "cand") (evalW_var s2 "NONE") hc1']
            simp [s2, s1, State.charge, State.setW, hA_eq, ht_lt_none]
          -- Bound `done.length + 1 ≤ G.n + G.m` via `(forestNodes A).Nodup`
          have hdone_bound : done.length + 1 ≤ G.n + G.m := by
            have hlen_eq := hperm.length_eq
            have hA_len : A.length ≤ (forestNodes A).length := by
              rw [length_forestNodes]; exact HeapInv.length_le_forestSize A
            have hA_nf : (forestNodes A).length ≤ st.w "nextFree" :=
              nodup_le_bound hA.nodup (fun u hu => by
                rw [forestNodes, List.mem_flatMap] at hu
                obtain ⟨r, hr, hur⟩ := hu; exact (hA.valid r hr).mem_lt hur)
            have hrem_pos : 1 ≤ rem.length := by rw [hrem_eq]; simp; omega
            rw [List.length_append] at hlen_eq
            omega
          have hdone_lt_roots : done.length < cur.wlen "roots" := by rw [cgm.len_roots]; omega
          have hdone_succ_cap : done.length + 1 < cur.cap := by have := cgm.cap_bounds; omega
          let b0 := s2.charge 1
          let b1 := (b0.storeW "A" idx (cur.w "NONE")).charge 1
          let b2 := (b1.storeW "roots" done.length t.root).charge 1
          let b3 := (b2.setW "rootsLen" (done.length + 1)).charge 1
          have hb1 : Runs (Stmt.wstore "A" (wv "idx") (wv "NONE")) b0 b1 :=
            Runs.wstore (by simp [b0, s2, s1, wv, State.charge, State.setW, idx])
              (by simp [b0, s2, s1, wv, State.charge, State.setW]) hidx_lt_A
          have hb2 : Runs (Stmt.wstore "roots" (wv "rootsLen") (wv "cand")) b1 b2 :=
            Runs.wstore (by simp [b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hrlen])
              (by simp [b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hA_eq])
              (by show done.length < cur.wlen "roots"; exact hdone_lt_roots)
          have hb3 : Runs (Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1)) b2 b3 :=
            Runs.wset (evalW_add (by simp [b2, b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hrlen])
              (evalW_lit hc1') hdone_succ_cap)
          -- Update `minIdx`
          have hmin_upd : ∃ (b4 : Memory),
              Runs (Stmt.ite (wv "minIdx" =ʷ wv "NONE")
                (Stmt.wset "minIdx" (wv "cand"))
                (seqList [
                  Stmt.vle "cmp" (vld "key" (wv "cand")) (vld "key" (wv "minIdx")),
                  Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "cand")) Stmt.skip
                ])) b3 b4 ∧
              (∃ tm ∈ done ++ [t], tm.root = b4.w "minIdx" ∧
                ∀ t' ∈ done ++ [t], b4.va "key" tm.root ≤ b4.va "key" t'.root) ∧
              b4.cost ≤ b3.cost + 6 ∧
              (∀ r, r ≠ "minIdx" → r ≠ "cmp" → b4.w r = b3.w r) ∧
              b4.cap = b3.cap ∧ b4.wlen = b3.wlen ∧ b4.vlen = b3.vlen ∧
              b4.v = b3.v ∧ b4.wa = b3.wa ∧ b4.va = b3.va := by
            rcases hmin with ⟨rfl, hmin_none⟩ | ⟨tm, htm_mem, htm_root, htm_le⟩
            · -- `done = []`, `minIdx = NONE`
              have hmcond : evalW b3 (wv "minIdx" =ʷ wv "NONE") = some 1 := by
                change evalW b3 (WExpr.eq (WExpr.var "minIdx") (WExpr.var "NONE")) = some 1
                rw [evalW_eq (evalW_var b3 "minIdx") (evalW_var b3 "NONE") hc1']
                simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hmin_none]
              let m0 := b3.charge 1
              let m1 := (m0.setW "minIdx" t.root).charge 1
              have hm1 : Runs (Stmt.wset "minIdx" (wv "cand")) m0 m1 :=
                Runs.wset (by simp [m0, b3, b2, b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hA_eq])
              refine ⟨m1, Runs.ite_true hmcond (by omega) hm1,
                ⟨t, by simp, by simp [m1, State.charge, State.setW], by intro t' ht'; simp at ht'; subst ht'; exact le_rfl⟩,
                by simp [m1, m0, State.charge, State.setW],
                fun r hr1 _ => by simp [m1, m0, State.charge, State.setW, hr1],
                rfl, rfl, rfl, rfl, rfl, rfl⟩
            · -- `done ≠ []`, `tm ∈ done`, `tm.root = cur.w "minIdx"`
              have htm_in_A : tm ∈ A := hperm.subset (List.mem_append_left _ htm_mem)
              have htm_lt_nf : tm.root < cur.w "nextFree" := by
                rw [hdf.w_static "nextFree" (by simp)]
                exact (hA.valid tm htm_in_A).mem_lt tm.root_mem_nodes
              have htm_ne_none : tm.root ≠ cur.w "NONE" := by rw [cgm.w_NONE]; omega
              have htm_lt_key : tm.root < cur.vlen "key" := by rw [cgm.len_key]; omega
              have hmcond : evalW b3 (wv "minIdx" =ʷ wv "NONE") = some 0 := by
                change evalW b3 (WExpr.eq (WExpr.var "minIdx") (WExpr.var "NONE")) = some 0
                rw [evalW_eq (evalW_var b3 "minIdx") (evalW_var b3 "NONE") hc1']
                simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, ← htm_root, htm_ne_none]
              let m0 := b3.charge 1
              let cbit : ℕ := if cur.va "key" t.root ≤ cur.va "key" tm.root then 1 else 0
              let m1 := (m0.setW "cmp" cbit).charge 1
              have hm1 : Runs (Stmt.vle "cmp" (vld "key" (wv "cand")) (vld "key" (wv "minIdx"))) m0 m1 :=
                Runs.vle
                  (by
                    have hld := evalV_load (s := m0) (arr := "key") (evalW_var m0 "cand")
                      (by show m0.w "cand" < cur.vlen "key"
                          simp [m0, b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hA_eq, ht_lt_key])
                    simpa [vld, wv, m0, b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hA_eq] using hld)
                  (by
                    have hld := evalV_load (s := m0) (arr := "key") (evalW_var m0 "minIdx")
                      (by show m0.w "minIdx" < cur.vlen "key"
                          simp [m0, b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, ← htm_root, htm_lt_key])
                    simpa [vld, wv, m0, b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, ← htm_root] using hld)
                  hc1'
              by_cases hkle : cur.va "key" t.root ≤ cur.va "key" tm.root
              · have hcbit : cbit = 1 := by simp [cbit, hkle]
                let m2 := m1.charge 1
                let m3 := (m2.setW "minIdx" t.root).charge 1
                have hm3 : Runs (Stmt.wset "minIdx" (wv "cand")) m2 m3 :=
                  Runs.wset (by simp [m2, m1, m0, b3, b2, b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hA_eq])
                refine ⟨m3, Runs.ite_false hmcond (Runs.seq hm1
                    (Runs.ite_true (c := wv "cmp") (k := 1) (by simp [m1, wv, State.charge, State.setW, hcbit]) (by omega) hm3)),
                  ⟨t, by simp, by simp [m3, State.charge, State.setW], fun t' ht' => by
                    simp only [List.mem_append, List.mem_singleton] at ht'
                    rcases ht' with h1 | rfl
                    · exact hkle.trans (htm_le t' h1)
                    · exact le_rfl⟩,
                  by simp [m3, m2, m1, m0, State.charge, State.setW],
                  fun r hr1 hr2 => by simp [m3, m2, m1, m0, State.charge, State.setW, hr1, hr2],
                  rfl, rfl, rfl, rfl, rfl, rfl⟩
              · have hcbit : cbit = 0 := by simp [cbit, hkle]
                have hkle' : cur.va "key" tm.root ≤ cur.va "key" t.root := le_of_not_ge hkle
                let m2 := m1.charge 1
                let m3 := m2.charge 1
                refine ⟨m3, Runs.ite_false hmcond (Runs.seq hm1
                    (Runs.ite_false (c := wv "cmp") (by simp [m1, wv, State.charge, State.setW, hcbit]) (Runs.skip m2))),
                  ⟨tm, List.mem_append_left _ htm_mem,
                    by simp [m3, m2, m1, m0, b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, htm_root],
                    fun t' ht' => by
                      simp only [List.mem_append, List.mem_singleton] at ht'
                      rcases ht' with h1 | rfl
                      · exact htm_le t' h1
                      · exact hkle'⟩,
                  by simp [m3, m2, m1, m0, State.charge, State.setW],
                  fun r _ hr2 => by simp [m3, m2, m1, m0, State.charge, State.setW, hr2],
                  rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨b4, hb4_run, hb4_min, hb4_cost, hb4_w, hb4_cap, hb4_wlen, hb4_vlen, hb4_v, hb4_wa, hb4_va⟩ := hmin_upd
          have hb4_df : DeleteLoopFrame st b4 :=
            hdf.trans ⟨hb4_cap, fun a => congrFun hb4_wlen a, fun a => congrFun hb4_vlen a,
              fun r hr => by
                rw [hb4_w r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW],
              fun r => congrFun hb4_v r,
              fun a i => congrFun (congrFun hb4_va a) i,
              fun a ha i => by
                rw [show b4.wa a i = b3.wa a i from congrFun (congrFun hb4_wa a) i]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW]⟩
          have hb4_wa_eq : ∀ a i, b4.wa a i = b3.wa a i := fun a i => congrFun (congrFun hb4_wa a) i
          have hnone_b4 : b4.w "NONE" = cur.w "NONE" := by
            rw [hb4_w "NONE" (by decide) (by decide)]
            simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW]
          have hnf_b4 : cur.w "nextFree" ≤ b4.w "nextFree" := by
            rw [hb4_w "nextFree" (by decide) (by decide)]
            simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW]
          have hperm_rem : rem.Perm (t :: rem1) := by
            rw [hrem_eq]; exact List.perm_middle
          refine ⟨b4, done ++ [t], rem1,
            Runs.ite_true hcand_cond (by omega) (Runs.seq hb1 (Runs.seq hb2 (Runs.seq hb3 hb4_run))),
            by rw [hb4_w "idx" (by decide) (by decide)]
               simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, idx],
            by rw [hb4_w "rootsLen" (by decide) (by decide)]
               simp [b3, State.charge, State.setW],
            ?_, ?_, ?_, ?_, ?_, Or.inr hb4_min, ?_,
            fun a ha i => by rw [hb4_wa_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl <;> simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW],
            hb4_df⟩
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            rw [hb4_wa_eq]
            by_cases hlt : i < done.length
            · rw [List.getElem_append_left hlt]
              have hne : i ≠ done.length := Nat.ne_of_lt hlt
              simpa [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hne] using hrt i hlt
            · have heq : i = done.length := by omega
              subst heq
              simp [b3, b2, State.charge, State.setW, State.storeW]
          · have hp1 : List.Perm ((done ++ [t]) ++ rem1) (done ++ (t :: rem1)) := by simp [List.append_assoc]
            exact (hp1.trans (List.Perm.append_left done hperm_rem.symm)).trans hperm
          · have hnd_rem1 : (forestNodes rem1).Nodup := by
              have hp : (forestNodes rem).Perm (t.nodes ++ forestNodes rem1) := by
                simpa [forestNodes_cons, forestNodes] using hperm_rem.flatMap (fun _ _ => List.Perm.refl _)
              exact (List.nodup_append.mp (hrem.nodup.perm hp)).2.1
            have hrk_nd1 : (rem1.map (fun r => b4.wa "rank" r.root)).Nodup := by
              have heq_map : rem1.map (fun r => b4.wa "rank" r.root) = rem1.map (fun r => cur.wa "rank" r.root) :=
                List.map_congr_left fun r _ => by rw [hb4_wa_eq]; rfl
              rw [heq_map]
              have hp := hperm_rem.map (fun r => cur.wa "rank" r.root)
              exact (List.nodup_cons.mp (hrem.ranks_nodup.perm hp)).2
            refine ⟨fun r hr => (hrem.valid r (hperm_rem.symm.subset (List.mem_cons_of_mem _ hr))).congr
                ((List.nodup_flatMap.mp hnd_rem1).1 r hr) hnone_b4 hnf_b4
                (fun u _ => by rw [hb4_wa_eq]; rfl)
                (fun u _ => by rw [hb4_wa_eq]; rfl)
                (fun u _ => congrFun (congrFun hb4_va "key") u)
                (fun u _ => by rw [hb4_wa_eq]; rfl)
                (fun u _ => by rw [hb4_wa_eq]; rfl)
                (fun u _ _ => by rw [hb4_wa_eq]; rfl),
              fun r hr => by
                rw [hb4_wa_eq, hnone_b4]
                exact hrem.full r (hperm_rem.symm.subset (List.mem_cons_of_mem _ hr)),
              hnd_rem1,
              fun r hr => by
                rw [hb4_wa_eq, hb4_w "maxRankCap" (by decide) (by decide)]
                exact hrem.ranks_lt r (hperm_rem.symm.subset (List.mem_cons_of_mem _ hr)),
              hrk_nd1,
              fun j hj => by
                have hj' : j < cur.w "maxRankCap" := by
                  rw [hb4_w "maxRankCap" (by decide) (by decide)] at hj
                  simpa [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hj
                by_cases hji : j = idx
                · subst hji
                  refine Or.inr ⟨?_, ?_⟩
                  · intro r hr hrk
                    rw [hb4_wa_eq] at hrk
                    have hp := hperm_rem.map (fun x => cur.wa "rank" x.root)
                    have hnd_rk := List.nodup_cons.mp (hrem.ranks_nodup.perm hp)
                    exact hnd_rk.1 (by dsimp only; rw [ht_rk]; exact List.mem_map.mpr ⟨r, hr, hrk⟩)
                  · rw [hb4_wa_eq, hnone_b4]
                    simp [b3, b2, b1, State.charge, State.setW, State.storeW]
                · rcases hrem.slots j hj' with ⟨r, hr_mem, hr_rk, hr_A⟩ | ⟨hno, hA_j⟩
                  · have hne_rt : r ≠ t := by intro heq; subst heq; exact hji (hr_rk.symm.trans ht_rk)
                    have hr_rem1 : r ∈ rem1 := by
                      rcases List.mem_cons.mp (hperm_rem.subset hr_mem) with rfl | h1
                      · exact (hne_rt rfl).elim
                      · exact h1
                    refine Or.inl ⟨r, hr_rem1, ?_, ?_⟩
                    · rw [hb4_wa_eq]; exact hr_rk
                    · rw [hb4_wa_eq]; simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hji, hr_A]
                  · refine Or.inr ⟨fun r hr => by
                      rw [hb4_wa_eq]; exact hno r (hperm_rem.symm.subset (List.mem_cons_of_mem _ hr)), ?_⟩
                    rw [hb4_wa_eq, hnone_b4]
                    simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hji, hA_j]⟩
          · intro r hr
            rw [hb4_wa_eq]
            have h1 := hge r (hperm_rem.symm.subset (List.mem_cons_of_mem _ hr))
            have hne : cur.wa "rank" r.root ≠ idx := by
              intro heq
              have hp := hperm_rem.map (fun x => cur.wa "rank" x.root)
              have hnd_rk := List.nodup_cons.mp (hrem.ranks_nodup.perm hp)
              exact hnd_rk.1 (by dsimp only; rw [ht_rk]; exact List.mem_map.mpr ⟨r, hr, heq⟩)
            show idx + 1 ≤ cur.wa "rank" r.root
            omega
          · intro j hj
            rw [hb4_wa_eq, hnone_b4]
            by_cases hji : j = idx
            · subst hji; simp [b3, b2, b1, State.charge, State.setW, State.storeW]
            · simp [b3, b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hji, hclear j (by omega)]
          · have hc_b3 : b3.cost = s2.cost + 4 := rfl
            omega
        · -- Empty bucket `A[idx] = NONE`
          have hcand_cond : evalW s2 (wv "cand" <ʷ wv "NONE") = some 0 := by
            change evalW s2 (WExpr.lt (WExpr.var "cand") (WExpr.var "NONE")) = some 0
            rw [evalW_lt (evalW_var s2 "cand") (evalW_var s2 "NONE") hc1']
            simp [s2, s1, State.charge, State.setW, hA_eq]
          let b0 := s2.charge 1
          let b1 := b0.charge 1
          have hb1_df : DeleteLoopFrame st b1 :=
            hdf.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
              fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1, b0, s2, s1, State.charge, State.setW],
              fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
          have hnone_b1 : b1.w "NONE" = cur.w "NONE" := by simp [b1, b0, s2, s1, State.charge, State.setW]
          have hnf_b1 : cur.w "nextFree" ≤ b1.w "nextFree" := by simp [b1, b0, s2, s1, State.charge, State.setW]
          refine ⟨b1, done, rem,
            Runs.ite_false hcand_cond (Runs.skip b0),
            by simp [b1, b0, s2, s1, State.charge, State.setW, idx],
            by simp [b1, b0, s2, s1, State.charge, State.setW, hrlen],
            hrt, hperm,
            ⟨fun r hr => (hrem.valid r hr).congr ((List.nodup_flatMap.mp hrem.nodup).1 r hr)
               hnone_b1 hnf_b1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
               (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
             fun r hr => by simpa [b1, b0, s2, s1, State.charge, State.setW] using hrem.full r hr,
             hrem.nodup,
             fun r hr => by simpa [b1, b0, s2, s1, State.charge, State.setW] using hrem.ranks_lt r hr,
             hrem.ranks_nodup,
             fun i hi => by
               have hi' : i < cur.w "maxRankCap" := by simpa [b1, b0, s2, s1, State.charge, State.setW] using hi
               simpa [b1, b0, s2, s1, State.charge, State.setW] using hrem.slots i hi'⟩,
            fun t ht => by
              have h1 := hge t ht
              have h2 := hno_t t ht
              show idx + 1 ≤ cur.wa "rank" t.root; omega,
            fun j hj => by
              by_cases hji : j = idx
              · subst hji; simpa [b1, b0, s2, s1, State.charge, State.setW] using hA_eq
              · simpa [b1, b0, s2, s1, State.charge, State.setW] using hclear j (by omega),
            by simpa [b1, b0, s2, s1, State.charge, State.setW] using hmin,
            by simp [b1, b0, State.charge], fun _ _ _ => rfl, hb1_df⟩
      obtain ⟨s3, done1, rem1, hs3_run, hs3_idx, hs3_rlen, hs3_rt, hs3_perm, hs3_rem, hs3_ge, hs3_clr, hs3_min, hs3_cost, hs3_wa_tree, hs3_df⟩ := hbranch
      have hidx_succ_cap : idx + 1 < s3.cap := by
        rw [hs3_df.cap_eq]
        have h1 := gm.cap_bounds
        have h2 := gm.w_maxRankCap
        have h3 := hdf.w_static "maxRankCap" (by simp)
        omega
      let s4 := (s3.setW "idx" (idx + 1)).charge 1
      have hs4 : Runs (Stmt.wset "idx" (wv "idx" +ʷ wl 1)) s3 s4 :=
        Runs.wset (evalW_add (by simp [wv, hs3_idx]) (evalW_lit (by rw [hs3_df.cap_eq]; exact hc1)) hidx_succ_cap)
      have hs4_df : DeleteLoopFrame st s4 :=
        hs3_df.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
          fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s4, State.charge, State.setW],
          fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      have hnone_s4 : s4.w "NONE" = s3.w "NONE" := by simp [s4, State.charge, State.setW]
      have hnf_s4 : s3.w "nextFree" ≤ s4.w "nextFree" := by simp [s4, State.charge, State.setW]
      have hbody := Runs.seq hs2 (Runs.seq hs3_run hs4)
      obtain ⟨res, F, hrec_run, hF_perm, hF_rlen, hF_rt, hF_A, hF_min, hF_cost, hF_wa_tree, hF_df⟩ :=
        ih s4 done1 rem1
          (by rw [show s4.w "idx" = idx + 1 by simp [s4, State.charge, State.setW]]
              rw [hs4_df.w_static "maxRankCap" (by simp), ← hdf.w_static "maxRankCap" (by simp)]; omega)
          (by simp [s4, State.charge, State.setW, hs3_rlen])
          hs3_rt hs3_perm
          ⟨fun r hr => (hs3_rem.valid r hr).congr ((List.nodup_flatMap.mp hs3_rem.nodup).1 r hr)
             hnone_s4 hnf_s4 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
             (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
           fun r hr => by simpa [s4, State.charge, State.setW] using hs3_rem.full r hr,
           hs3_rem.nodup,
           fun r hr => by simpa [s4, State.charge, State.setW] using hs3_rem.ranks_lt r hr,
           hs3_rem.ranks_nodup,
           fun i hi => by
             have hi' : i < s3.w "maxRankCap" := by simpa [s4, State.charge, State.setW] using hi
             simpa [s4, State.charge, State.setW] using hs3_rem.slots i hi'⟩
          (by intro t ht; simpa [s4, State.charge, State.setW] using hs3_ge t ht)
          (by intro j hj; simpa [s4, State.charge, State.setW] using hs3_clr j (by simpa [s4, State.charge, State.setW] using hj))
          (by simpa [s4, State.charge, State.setW] using hs3_min)
          hs4_df
      refine ⟨res, F, Runs.while_step hcond (by omega) hbody hrec_run,
        hF_perm, hF_rlen, hF_rt, hF_A, hF_min, ?_,
        fun a ha i => (hF_wa_tree a ha i).trans (hs3_wa_tree a ha i), hF_df⟩
      have hc1' : s1.cost = cur.cost + 1 := rfl
      have hc2' : s2.cost = s1.cost + 1 := rfl
      have hc4' : s4.cost = s3.cost + 1 := rfl
      omega
  -- Invoke `hloop` from `st1`
  have hst1_df : DeleteLoopFrame st st1 :=
    ⟨rfl, fun _ => rfl, fun _ => rfl,
     fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [st1, st0, State.charge, State.setW],
     fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hnone1 : st1.w "NONE" = st.w "NONE" := by simp [st1, st0, State.charge, State.setW]
  have hnf1 : st.w "nextFree" ≤ st1.w "nextFree" := by simp [st1, st0, State.charge, State.setW]
  obtain ⟨st3, F, hloop_run, hF_perm, hF_rlen, hF_rt, hF_A, hF_min, hF_cost, hF_wa_tree, hF_df⟩ :=
    hloop (st.w "maxRankCap") st1 [] A
      (by simp [st1, st0, State.charge, State.setW])
      (by simp [st1, st0, State.charge, State.setW, hrlen0])
      (fun i hi => (Nat.not_lt_zero i hi).elim)
      (List.Perm.refl _)
      ⟨fun r hr => (hA.valid r hr).congr ((List.nodup_flatMap.mp hA.nodup).1 r hr)
         hnone1 hnf1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
         (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
       fun r hr => by simpa [st1, st0, State.charge, State.setW] using hA.full r hr,
       hA.nodup,
       fun r hr => by simpa [st1, st0, State.charge, State.setW] using hA.ranks_lt r hr,
       hA.ranks_nodup,
       fun i hi => by
         have hi' : i < st.w "maxRankCap" := by simpa [st1, st0, State.charge, State.setW] using hi
         simpa [st1, st0, State.charge, State.setW] using hA.slots i hi'⟩
      (fun _ _ => by simp [st1, State.charge, State.setW])
      (fun j hj => by simp [st1, State.charge, State.setW] at hj)
      (Or.inl ⟨rfl, by simp [st1, st0, State.charge, State.setW]⟩)
      hst1_df
  have hF_nd : (forestNodes F).Nodup := hA.nodup.perm (hF_perm.flatMap (fun _ _ => List.Perm.refl _)).symm
  refine ⟨st3, F, Runs.seq hstep0 (Runs.seq hstep1 hloop_run),
    hF_perm, hF_rlen, hF_rt, ?_, ?_, hF_nd, hF_A, hF_min, ?_, hF_df⟩
  · intro t ht
    have htA : t ∈ A := hF_perm.subset ht
    exact (hA.valid t htA).congr ((List.nodup_flatMap.mp hA.nodup).1 t htA)
      (hF_df.w_static "NONE" (by simp))
      (by rw [hF_df.w_static "nextFree" (by simp)])
      (fun u _ => hF_wa_tree "isRoot" (by simp) u)
      (fun u _ => hF_df.wa_static "item" (by simp) u)
      (fun u _ => hF_df.va_eq "key" u)
      (fun u _ => hF_wa_tree "rank" (by simp) u)
      (fun u _ => hF_wa_tree "child" (by simp) u)
      (fun u _ _ => hF_wa_tree "next" (by simp) u)
  · intro t ht
    rw [hF_df.wa_static "item" (by simp), hF_df.w_static "NONE" (by simp)]
    exact hA.full t (hF_perm.subset ht)
  · have hc0 : st0.cost = st.cost + 1 := rfl
    have hc1' : st1.cost = st0.cost + 1 := rfl
    omega

end HollowSSSP
