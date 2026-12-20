import Submission.RankedInsert

/-!
The three inner loops of `Code.stmtDeleteMin`:
1. `run_drainRoots` (`Code.stmtDrainRoots`)
2. `run_destroyChildren` + `run_destroyHollow` (`Code.stmtDestroyChildren`, `Code.stmtDestroyHollow`)
3. `run_rebuildRoots` (`Code.stmtRebuildRoots`)

Every loop uses the exact linear potential `cost + 16 * A.length + 10 * L.length + 45 * hollowDeg`
to bound total RAM steps with pure `omega` arithmetic.
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped NNReal

/-- Frame preserved across all three loops of `deleteMin`. -/
structure DeleteLoopFrame (s t : Memory) : Prop where
  cap_eq : t.cap = s.cap
  wlen_eq : ∀ a, t.wlen a = s.wlen a
  vlen_eq : ∀ a, t.vlen a = s.vlen a
  w_static : ∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "nextFree", "u_min"] : List String),
    t.w r = s.w r
  v_eq : ∀ r, t.v r = s.v r
  va_eq : ∀ a i, t.va a i = s.va a i
  wa_static : ∀ a ∈ (["src", "dst", "head", "enext", "reach", "settled", "item", "pos"] : List String),
    ∀ i, t.wa a i = s.wa a i

theorem DeleteLoopFrame.refl (s : Memory) : DeleteLoopFrame s s where
  cap_eq := rfl
  wlen_eq _ := rfl
  vlen_eq _ := rfl
  w_static _ _ := rfl
  v_eq _ := rfl
  va_eq _ _ := rfl
  wa_static _ _ _ := rfl

theorem DeleteLoopFrame.trans {s r t : Memory}
    (h1 : DeleteLoopFrame s r) (h2 : DeleteLoopFrame r t) : DeleteLoopFrame s t where
  cap_eq := h2.cap_eq.trans h1.cap_eq
  wlen_eq a := (h2.wlen_eq a).trans (h1.wlen_eq a)
  vlen_eq a := (h2.vlen_eq a).trans (h1.vlen_eq a)
  w_static x hx := (h2.w_static x hx).trans (h1.w_static x hx)
  v_eq x := (h2.v_eq x).trans (h1.v_eq x)
  va_eq a i := (h2.va_eq a i).trans (h1.va_eq a i)
  wa_static a ha i := (h2.wa_static a ha i).trans (h1.wa_static a ha i)

theorem DeleteLoopFrame.ofRanked {S : List ℕ} {s t : Memory} (rf : RankedFrame S s t) :
    DeleteLoopFrame s t where
  cap_eq := rf.cap_eq
  wlen_eq := rf.wlen_eq
  vlen_eq := rf.vlen_eq
  w_static r hr := rf.w_eq r (by intro hm; simp at hr hm; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hm)
  v_eq := rf.v_eq
  va_eq := rf.va_eq
  wa_static a ha i := rf.wa_other a (by intro hm; simp at ha hm; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hm) i

theorem DeleteLoopFrame.graphMem {G : Graph} {s t : Memory}
    (gm : GraphMem G s) (df : DeleteLoopFrame s t) : GraphMem G t :=
  gm.frame df.cap_eq
    (fun r hr => df.w_static r (by simp at hr ⊢; tauto))
    df.wlen_eq df.vlen_eq
    (fun a ha i => df.wa_static a (by simp at ha ⊢; tauto) i)
    (fun i => df.va_eq "w" i)

/-- Hollow-root destruction stack `L[0..Llen-1]` invariant.
    Note: hollow roots from `roots` have `isRoot = true`, while hollow children pushed in Loop 2
    keep `isRoot = false` (never read again before destruction). -/
structure StackInv (st : Memory) (L : List HTree) : Prop where
  len_eq : st.w "Llen" = L.length
  entries : ∀ (i : ℕ) (hi : i < L.length), st.wa "L" i = (L[i]).root
  valid : ∀ t ∈ L, ∃ b : Bool, HTree.Valid st b t
  hollow : ∀ t ∈ L, st.wa "item" t.root = st.w "NONE"

theorem StackInv.empty {st : Memory} (h : st.w "Llen" = 0) : StackInv st [] where
  len_eq := h
  entries i hi := (Nat.not_lt_zero i hi).elim
  valid := by simp
  hollow := by simp

theorem forestHollowDeg_congr {st st' : Memory} {F : List HTree}
    (hnone : st'.w "NONE" = st.w "NONE")
    (hitem : ∀ u ∈ forestNodes F, st'.wa "item" u = st.wa "item" u) :
    forestHollowDeg st' F = forestHollowDeg st F := by
  simp only [forestHollowDeg]
  congr 1
  refine List.map_congr_left fun t ht => HTree.hollowDeg_congr hnone fun u hu => ?_
  exact hitem u (List.mem_flatMap.mpr ⟨t, ht, hu⟩)

theorem BucketsInv.length_le_maxRankCap {st : Memory} {A : List HTree} (hb : BucketsInv st A) :
    A.length ≤ st.w "maxRankCap" := by
  have h1 := nodup_le_bound hb.ranks_nodup (fun r hr => by
    rw [List.mem_map] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact hb.ranks_lt t ht)
  simpa using h1

/-! ### Stage 1: `stmtDrainRoots` -/

theorem run_drainRoots {G : Graph} {st : Memory} {F : List HTree}
    (gm : GraphMem G st)
    (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hrlen : st.w "rootsLen" = F.length)
    (hroots : ∀ (i : ℕ) (hi : i < F.length), st.wa "roots" i = (F[i]).root)
    (hvalid : ∀ t ∈ F, HTree.Valid st true t)
    (hnd : (forestNodes F).Nodup)
    (hL0 : st.w "Llen" = 0)
    (hA0 : BucketsInv st []) :
    ∃ (st1 : Memory) (L1 A1 : List HTree),
      Runs stmtDrainRoots st st1 ∧
      StackInv st1 L1 ∧
      BucketsInv st1 A1 ∧
      st1.w "rootsLen" = 0 ∧
      (forestNodes L1 ++ forestNodes A1).Perm (forestNodes F) ∧
      forestHollowDeg st1 L1 + forestHollowDeg st1 A1 = forestHollowDeg st F ∧
      L1.length ≤ F.length ∧
      st1.cost + 16 * A1.length ≤ st.cost + 30 * F.length + 5 ∧
      DeleteLoopFrame st st1 := by
  have hcap := gm.cap_bounds
  have h1cap : 1 < st.cap := by omega
  have hszF : forestSize F ≤ G.n + G.m := by
    have hlt : ∀ u ∈ forestNodes F, u < st.w "nextFree" := by
      intro u hu
      simp only [forestNodes, List.mem_flatMap] at hu
      obtain ⟨t, ht, hut⟩ := hu
      exact (hvalid t ht).mem_lt hut
    rw [← length_forestNodes]
    exact (nodup_le_bound hnd hlt).trans hnf
  have hF_le : F.length ≤ G.n + G.m := (HeapInv.length_le_forestSize F).trans hszF
  -- Step 0: `idx := 0`
  let st0 := (st.setW "idx" 0).charge 1
  have hstep0 : Runs (Stmt.wset "idx" (wl 0)) st st0 := Runs.wset (evalW_lit (by omega))
  -- Loop invariant over remaining list `rem` with `F = done ++ rem`, `idx = done.length`
  have hloop : ∀ (rem : List HTree) (cur : Memory) (idx : ℕ) (L A : List HTree),
      cur.w "idx" = idx →
      cur.w "rootsLen" = idx + rem.length →
      idx + rem.length = F.length →
      (∀ (j : ℕ) (hj : j < rem.length), cur.wa "roots" (idx + j) = (rem[j]).root) →
      (∀ t ∈ rem, HTree.Valid cur true t) →
      StackInv cur L →
      BucketsInv cur A →
      L.length ≤ idx →
      ((forestNodes L ++ forestNodes A) ++ forestNodes rem).Perm (forestNodes F) →
      forestHollowDeg cur L + forestHollowDeg cur A + forestHollowDeg cur rem = forestHollowDeg st F →
      DeleteLoopFrame st cur →
      ∃ (res : Memory) (L' A' : List HTree),
        Runs (Stmt.while (wv "idx" <ʷ wv "rootsLen") (seqList [
          Stmt.wset "x" (wld "roots" (wv "idx")),
          Stmt.ite (wld "item" (wv "x") =ʷ wv "NONE")
            (seqList [
              Stmt.wstore "L" (wv "Llen") (wv "x"),
              Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)
            ])
            stmtRankedInsert,
          Stmt.wset "idx" (wv "idx" +ʷ wl 1)
        ])) cur res ∧
        StackInv res L' ∧
        BucketsInv res A' ∧
        (forestNodes L' ++ forestNodes A').Perm (forestNodes F) ∧
        forestHollowDeg res L' + forestHollowDeg res A' = forestHollowDeg st F ∧
        L'.length ≤ F.length ∧
        res.cost + 16 * A'.length ≤ cur.cost + 16 * A.length + 30 * rem.length + 1 ∧
        DeleteLoopFrame st res := by
    intro rem
    induction rem with
    | nil =>
      intro cur idx L A hidx hrlen' hsum _ _ hL hA hLle hperm hhd hdf
      have cgm := hdf.graphMem gm
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hcond : evalW cur (wv "idx" <ʷ wv "rootsLen") = some 0 := by
        change evalW cur (WExpr.lt (WExpr.var "idx") (WExpr.var "rootsLen")) = some 0
        rw [evalW_lt (evalW_var cur "idx") (evalW_var cur "rootsLen") hc1, hidx, hrlen']
        simp
      refine ⟨cur.charge 1, L, A, Runs.while_stop hcond,
        ⟨hL.len_eq, hL.entries,
          fun r hr => by
            obtain ⟨b, hb⟩ := hL.valid r hr
            exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp (hnd.perm hperm.symm)).1).1).1 r hr)
              rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
          hL.hollow⟩,
        ⟨fun r hr => (hA.valid r hr).congr ((List.nodup_flatMap.mp hA.nodup).1 r hr)
            rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
          hA.full, hA.nodup, hA.ranks_lt, hA.ranks_nodup, hA.slots⟩,
        by simpa [forestNodes] using hperm,
        by
          have h1 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := L) rfl (fun _ _ => rfl)
          have h2 := forestHollowDeg_congr (st := cur) (st' := cur.charge 1) (F := A) rfl (fun _ _ => rfl)
          have hnil : forestHollowDeg cur [] = 0 := rfl
          omega,
        by omega, by simp [State.charge]; omega,
        hdf.trans ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
    | cons t rest ih =>
      intro cur idx L A hidx hrlen' hsum hrt hrem_v hL hA hLle hperm hhd hdf
      have cgm := hdf.graphMem gm
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have cnf : cur.w "nextFree" ≤ G.n + G.m := by rw [hdf.w_static "nextFree" (by simp)]; exact hnf
      have hcond : evalW cur (wv "idx" <ʷ wv "rootsLen") = some 1 := by
        change evalW cur (WExpr.lt (WExpr.var "idx") (WExpr.var "rootsLen")) = some 1
        rw [evalW_lt (evalW_var cur "idx") (evalW_var cur "rootsLen") hc1, hidx, hrlen']
        simp
      have hnd_all : ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest)).Nodup := by
        simpa [forestNodes, List.flatMap_cons] using hnd.perm hperm.symm
      have hidx_lt_roots : idx < cur.wlen "roots" := by
        rw [cgm.len_roots]; simp only [List.length_cons] at hsum; omega
      have hrt0 : cur.wa "roots" idx = t.root := by
        have h0 := hrt 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
      have ht_v : HTree.Valid cur true t := hrem_v t (by simp)
      have ht_lt_nf : t.root < cur.w "nextFree" := ht_v.mem_lt t.root_mem_nodes
      have ht_lt_item : t.root < cur.wlen "item" := by rw [cgm.len_item]; omega
      let s1 := cur.charge 1
      let s2 := (s1.setW "x" t.root).charge 1
      have hs2 : Runs (Stmt.wset "x" (wld "roots" (wv "idx"))) s1 s2 :=
        Runs.wset (by
          have hld := evalW_load (s := s1) (arr := "roots") (evalW_var s1 "idx")
            (by show cur.w "idx" < cur.wlen "roots"; rw [hidx]; exact hidx_lt_roots)
          simpa [wld, wv, s1, State.charge, hidx, hrt0] using hld)
      -- Branch on `item[x] = NONE`
      have hitem_eval : evalW s2 (wld "item" (wv "x") =ʷ wv "NONE") =
          some (if cur.wa "item" t.root = cur.w "NONE" then 1 else 0) := by
        change evalW s2 (WExpr.eq (wld "item" (wv "x")) (WExpr.var "NONE")) = _
        have hld : evalW s2 (wld "item" (wv "x")) = some (cur.wa "item" t.root) := by
          rw [wld, wv, evalW_load (evalW_var s2 "x")
            (by show s2.w "x" < cur.wlen "item"; simp [s2, State.charge, State.setW, ht_lt_item])]
          simp [s2, s1, State.charge, State.setW]
        rw [evalW_eq hld (evalW_var s2 "NONE") hc1]
        simp [s2, s1, State.charge, State.setW]
      have hbranch : ∃ (s3 : Memory) (L1 A1 : List HTree),
          Runs (Stmt.ite (wld "item" (wv "x") =ʷ wv "NONE")
            (seqList [Stmt.wstore "L" (wv "Llen") (wv "x"), Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)])
            stmtRankedInsert) s2 s3 ∧
          s3.w "idx" = idx ∧
          s3.w "rootsLen" = idx + (t :: rest).length ∧
          (∀ (j : ℕ) (hj : j < rest.length), s3.wa "roots" (idx + 1 + j) = (rest[j]).root) ∧
          (∀ r ∈ rest, HTree.Valid s3 true r) ∧
          StackInv s3 L1 ∧
          BucketsInv s3 A1 ∧
          L1.length ≤ idx + 1 ∧
          ((forestNodes L1 ++ forestNodes A1) ++ forestNodes rest).Perm (forestNodes F) ∧
          forestHollowDeg s3 L1 + forestHollowDeg s3 A1 + forestHollowDeg s3 rest = forestHollowDeg st F ∧
          s3.cost + 16 * A1.length ≤ s2.cost + 16 * A.length + 25 ∧
          DeleteLoopFrame st s3 := by
        by_cases hhol : cur.wa "item" t.root = cur.w "NONE"
        · -- Hollow root: push `t` onto `L`
          have hLlen_lt : L.length < cur.wlen "L" := by
            rw [cgm.len_L]; simp only [List.length_cons] at hsum; omega
          have hLlen_cap : L.length + 1 < cur.cap := by
            have := cgm.cap_bounds; simp only [List.length_cons] at hsum; omega
          let b0 := s2.charge 1
          let b1 := (b0.storeW "L" L.length t.root).charge 1
          let b2 := (b1.setW "Llen" (L.length + 1)).charge 1
          have hb1 : Runs (Stmt.wstore "L" (wv "Llen") (wv "x")) b0 b1 :=
            Runs.wstore (by simp [b0, s2, s1, wv, State.charge, State.setW, hL.len_eq])
              (by simp [b0, s2, wv, State.charge, State.setW])
              (by show L.length < cur.wlen "L"; exact hLlen_lt)
          have hb2 : Runs (Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)) b1 b2 :=
            Runs.wset (evalW_add (by simp [b1, b0, s2, s1, wv, State.charge, State.setW, State.storeW, hL.len_eq])
              (evalW_lit hc1) hLlen_cap)
          have hb2_df : DeleteLoopFrame st b2 :=
            hdf.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW],
              fun _ => rfl, fun _ _ => rfl,
              fun a ha i => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW]⟩
          have hb2_L_valid : ∀ r ∈ L ++ [t], ∃ b : Bool, HTree.Valid b2 b r := by
            intro r hr
            simp only [List.mem_append, List.mem_singleton] at hr
            rcases hr with h1 | rfl
            · obtain ⟨b, hb⟩ := hL.valid r h1
              exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1 r h1)
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
            · exact ⟨true, ht_v.congr (List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1).1
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ _ => rfl)⟩
          have hb2_rem_valid : ∀ r ∈ rest, HTree.Valid b2 true r := fun r hr =>
            (hrem_v r (List.mem_cons_of_mem _ hr)).congr
              ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1).2.1).1 r hr)
              (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
              (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ _ => rfl)
          refine ⟨b2, L ++ [t], A, Runs.ite_true (c := wld "item" (wv "x") =ʷ wv "NONE")
            (by simpa [hhol] using hitem_eval) (by omega) (Runs.seq hb1 hb2),
            by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hidx],
            by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hrlen'],
            fun j hj => by
              have := hrt (j + 1) (by simp; omega)
              simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, Nat.add_assoc, Nat.add_comm 1 j] using this,
            hb2_rem_valid,
            ?_, ?_, by simp; omega, ?_, ?_, ?_, hb2_df⟩
          · refine ⟨by simp [b2, State.charge, State.setW], ?_, hb2_L_valid, ?_⟩
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < L.length
              · rw [List.getElem_append_left hlt]
                have hne : i ≠ L.length := Nat.ne_of_lt hlt
                simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW, hne] using hL.entries i hlt
              · have heq : i = L.length := by omega
                subst heq
                simp [b2, b1, State.charge, State.setW, State.storeW]
            · intro r hr
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with h1 | rfl
              · simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hL.hollow r h1
              · simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hhol
          · refine ⟨fun r hr => (hA.valid r hr).congr ((List.nodup_flatMap.mp hA.nodup).1 r hr)
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW])
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ _ => rfl),
              fun r hr => by simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hA.full r hr,
              hA.nodup,
              fun r hr => by simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hA.ranks_lt r hr,
              hA.ranks_nodup,
              fun i hi => by
                have hi' : i < cur.w "maxRankCap" := by simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hi
                simpa [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW] using hA.slots i hi'⟩
          · have hp : List.Perm ((forestNodes (L ++ [t]) ++ forestNodes A) ++ forestNodes rest)
                ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest)) := by
              simp only [forestNodes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
              have ha1 : ((L.flatMap HTree.nodes ++ t.nodes) ++ A.flatMap HTree.nodes) ++ rest.flatMap HTree.nodes =
                  L.flatMap HTree.nodes ++ ((t.nodes ++ A.flatMap HTree.nodes) ++ rest.flatMap HTree.nodes) := by
                simp [List.append_assoc]
              have ha2 : (L.flatMap HTree.nodes ++ A.flatMap HTree.nodes) ++ (t.nodes ++ rest.flatMap HTree.nodes) =
                  L.flatMap HTree.nodes ++ ((A.flatMap HTree.nodes ++ t.nodes) ++ rest.flatMap HTree.nodes) := by
                simp [List.append_assoc]
              rw [ha1, ha2]
              exact List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
            exact hp.trans (by simpa [forestNodes, List.flatMap_cons] using hperm)
          · have hnone_b2 : b2.w "NONE" = cur.w "NONE" := by simp [b2, b1, b0, s2, s1, State.charge, State.setW, State.storeW]
            have h1 : forestHollowDeg b2 (L ++ [t]) = forestHollowDeg cur L + HTree.hollowDeg cur t := by
              simp only [forestHollowDeg, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
              have hL' : L.map (HTree.hollowDeg b2) = L.map (HTree.hollowDeg cur) :=
                List.map_congr_left fun _ _ => HTree.hollowDeg_congr hnone_b2 (fun _ _ => rfl)
              have ht' : HTree.hollowDeg b2 t = HTree.hollowDeg cur t := HTree.hollowDeg_congr hnone_b2 (fun _ _ => rfl)
              rw [hL', ht']; omega
            have h2 : forestHollowDeg b2 A = forestHollowDeg cur A := forestHollowDeg_congr hnone_b2 (fun _ _ => rfl)
            have h3 : forestHollowDeg b2 rest = forestHollowDeg cur rest := forestHollowDeg_congr hnone_b2 (fun _ _ => rfl)
            have hcons : forestHollowDeg cur (t :: rest) = HTree.hollowDeg cur t + forestHollowDeg cur rest := by
              simp [forestHollowDeg]
            omega
          · simp [b2, b1, b0, State.charge, State.setW, State.storeW]; omega
        · -- Full root: call `run_rankedInsert`!
          let b0 := s2.charge 1
          have hb0_df : DeleteLoopFrame st b0 :=
            hdf.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b0, s2, s1, State.charge, State.setW],
              fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
          have hb0_gm := hb0_df.graphMem gm
          have hb0_nf : b0.w "nextFree" ≤ G.n + G.m := by
            rw [hb0_df.w_static "nextFree" (by simp)]; exact hnf
          have hnd_tA : (t.nodes ++ forestNodes A).Nodup := by
            have hp : List.Perm ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest))
                ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
              have h1 : (forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest) =
                  forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest) := by simp [List.append_assoc]
              have h2 : List.Perm (forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest))
                  (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest)) :=
                List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
              have h3 : List.Perm (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest))
                  ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
                have e1 : forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest) =
                    (forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest := by simp [List.append_assoc]
                have e2 : (t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest) =
                    ((t.nodes ++ forestNodes A) ++ forestNodes L) ++ forestNodes rest := by simp [List.append_assoc]
                rw [e1, e2]
                exact List.Perm.append_right _ List.perm_append_comm
              rw [h1]; exact h2.trans h3
            exact (List.nodup_append.mp (hnd_all.perm hp)).1
          have hsz_tA : t.size + forestSize A ≤ G.n + G.m := by
            have hle : (t.nodes ++ forestNodes A).length ≤ (forestNodes F).length := by
              have hp : List.Perm ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest))
                  ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
                have h1 : (forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest) =
                    forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest) := by simp [List.append_assoc]
                have h2 : List.Perm (forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest))
                    (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest)) :=
                  List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
                have h3 : List.Perm (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest))
                    ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
                  have e1 : forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest) =
                      (forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest := by simp [List.append_assoc]
                  have e2 : (t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest) =
                      ((t.nodes ++ forestNodes A) ++ forestNodes L) ++ forestNodes rest := by simp [List.append_assoc]
                  rw [e1, e2]
                  exact List.Perm.append_right _ List.perm_append_comm
                rw [h1]; exact h2.trans h3
              have hperm' : List.Perm ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest)) (forestNodes F) := by
                simpa only [forestNodes, List.flatMap_cons] using hperm
              have hlen_eq := (hp.symm.trans hperm').length_eq
              rw [List.length_append] at hlen_eq; omega
            rw [List.length_append, HTree.length_nodes, length_forestNodes, length_forestNodes] at hle
            omega
          have hb0_tv : HTree.Valid b0 true t :=
            ht_v.congr (List.nodup_append.mp hnd_tA).1
              (by simp [b0, s2, s1, State.charge, State.setW]) (by simp [b0, s2, s1, State.charge, State.setW])
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ _ => rfl)
          have hb0_b : BucketsInv b0 A :=
            ⟨fun r hr => (hA.valid r hr).congr ((List.nodup_flatMap.mp hA.nodup).1 r hr)
                (by simp [b0, s2, s1, State.charge, State.setW]) (by simp [b0, s2, s1, State.charge, State.setW])
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ _ => rfl),
              fun r hr => by simpa [b0, s2, s1, State.charge, State.setW] using hA.full r hr,
              hA.nodup,
              fun r hr => by simpa [b0, s2, s1, State.charge, State.setW] using hA.ranks_lt r hr,
              hA.ranks_nodup,
              fun i hi => by
                have hi' : i < cur.w "maxRankCap" := by simpa [b0, s2, s1, State.charge, State.setW] using hi
                simpa [b0, s2, s1, State.charge, State.setW] using hA.slots i hi'⟩
          obtain ⟨s3, A1, k, hri_run, hA1_b, hk, hperm_A1, hhd_A1, hcost_ri, hrf_ri⟩ :=
            run_rankedInsert hb0_gm hb0_nf
              (by simp [b0, s2, State.charge, State.setW])
              hb0_tv (by simpa [b0, s2, s1, State.charge, State.setW] using hhol)
              hb0_b hnd_tA hsz_tA
          have hdisj_tA : ∀ u ∈ forestNodes L ++ forestNodes rest, u ∉ t.nodes ++ forestNodes A := by
            intro u hu htA
            have hp : List.Perm ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest))
                ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
              have h1 : (forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest) =
                  forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest) := by simp [List.append_assoc]
              have h2 : List.Perm (forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest))
                  (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest)) :=
                List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
              have h3 : List.Perm (forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest))
                  ((t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest)) := by
                have e1 : forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest) =
                    (forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest := by simp [List.append_assoc]
                have e2 : (t.nodes ++ forestNodes A) ++ (forestNodes L ++ forestNodes rest) =
                    ((t.nodes ++ forestNodes A) ++ forestNodes L) ++ forestNodes rest := by simp [List.append_assoc]
                rw [e1, e2]
                exact List.Perm.append_right _ List.perm_append_comm
              rw [h1]; exact h2.trans h3
            exact (List.nodup_append.mp (hnd_all.perm hp)).2.2 u htA u hu rfl
          have hs3_L_v : ∀ r ∈ L, ∃ b : Bool, HTree.Valid s3 b r := by
            intro r hr
            obtain ⟨b, hb⟩ := hL.valid r hr
            have hnd_r : r.nodes.Nodup :=
              (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1 r hr
            have hout : ∀ u ∈ r.nodes, u ∉ t.nodes ++ forestNodes A := fun u hu =>
              hdisj_tA u (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hu⟩))
            exact ⟨b, hb.congr hnd_r
              ((hrf_ri.w_eq "NONE" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW]))
              (by rw [hrf_ri.w_eq "nextFree" (by simp)]; simp [b0, s2, s1, State.charge, State.setW])
              (fun u hu => hrf_ri.wa_outside "isRoot" (by simp) u (hout u hu))
              (fun u _ => hrf_ri.wa_other "item" (by simp) u)
              (fun u _ => hrf_ri.va_eq "key" u)
              (fun u hu => hrf_ri.wa_outside "rank" (by simp) u (hout u hu))
              (fun u hu => hrf_ri.wa_outside "child" (by simp) u (hout u hu))
              (fun u hu _ => hrf_ri.wa_outside "next" (by simp) u (hout u hu))⟩
          have hs3_rest_v : ∀ r ∈ rest, HTree.Valid s3 true r := by
            intro r hr
            have hnd_r : r.nodes.Nodup :=
              (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1).2.1).1 r hr
            have hout : ∀ u ∈ r.nodes, u ∉ t.nodes ++ forestNodes A := fun u hu =>
              hdisj_tA u (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hu⟩))
            exact (hrem_v r (List.mem_cons_of_mem _ hr)).congr hnd_r
              ((hrf_ri.w_eq "NONE" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW]))
              (by rw [hrf_ri.w_eq "nextFree" (by simp)]; simp [b0, s2, s1, State.charge, State.setW])
              (fun u hu => hrf_ri.wa_outside "isRoot" (by simp) u (hout u hu))
              (fun u _ => hrf_ri.wa_other "item" (by simp) u)
              (fun u _ => hrf_ri.va_eq "key" u)
              (fun u hu => hrf_ri.wa_outside "rank" (by simp) u (hout u hu))
              (fun u hu => hrf_ri.wa_outside "child" (by simp) u (hout u hu))
              (fun u hu _ => hrf_ri.wa_outside "next" (by simp) u (hout u hu))
          refine ⟨s3, L, A1, Runs.ite_false (c := wld "item" (wv "x") =ʷ wv "NONE")
            (by simpa [hhol] using hitem_eval) hri_run,
            (hrf_ri.w_eq "idx" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW, hidx]),
            (hrf_ri.w_eq "rootsLen" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW, hrlen']),
            fun j hj => by
              rw [hrf_ri.wa_other "roots" (by simp)]
              have := hrt (j + 1) (by simp; omega)
              simpa [b0, s2, s1, State.charge, State.setW, Nat.add_assoc, Nat.add_comm 1 j] using this,
            hs3_rest_v,
            ?_, hA1_b, by omega, ?_, ?_, ?_, hb0_df.trans (DeleteLoopFrame.ofRanked hrf_ri)⟩
          · refine ⟨(hrf_ri.w_eq "Llen" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW, hL.len_eq]),
              fun i hi => by rw [hrf_ri.wa_other "L" (by simp)]; exact hL.entries i hi,
              hs3_L_v,
              fun r hr => by
                rw [hrf_ri.wa_other "item" (by simp), hrf_ri.w_eq "NONE" (by simp)]
                simpa [b0, s2, s1, State.charge, State.setW] using hL.hollow r hr⟩
          · have hp1 : List.Perm ((forestNodes L ++ forestNodes A1) ++ forestNodes rest)
                ((forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest) :=
              List.Perm.append_right _ (List.Perm.append_left _ hperm_A1)
            have hp2 : List.Perm ((forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest)
                ((forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest)) := by
              have e1 : (forestNodes L ++ (t.nodes ++ forestNodes A)) ++ forestNodes rest =
                  forestNodes L ++ ((t.nodes ++ forestNodes A) ++ forestNodes rest) := by simp [List.append_assoc]
              have e2 : (forestNodes L ++ forestNodes A) ++ (t.nodes ++ forestNodes rest) =
                  forestNodes L ++ ((forestNodes A ++ t.nodes) ++ forestNodes rest) := by simp [List.append_assoc]
              rw [e1, e2]
              exact List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
            exact (hp1.trans hp2).trans (by simpa [forestNodes, List.flatMap_cons] using hperm)
          · have hnone_s3 : s3.w "NONE" = cur.w "NONE" :=
              (hrf_ri.w_eq "NONE" (by simp)).trans (by simp [b0, s2, s1, State.charge, State.setW])
            have hnone_b0 : b0.w "NONE" = cur.w "NONE" := by simp [b0, s2, s1, State.charge, State.setW]
            have hL_hd : forestHollowDeg s3 L = forestHollowDeg cur L :=
              forestHollowDeg_congr hnone_s3 (fun u _ => hrf_ri.wa_other "item" (by simp) u)
            have hrest_hd : forestHollowDeg s3 rest = forestHollowDeg cur rest :=
              forestHollowDeg_congr hnone_s3 (fun u _ => hrf_ri.wa_other "item" (by simp) u)
            have hA_b0 : forestHollowDeg b0 A = forestHollowDeg cur A :=
              forestHollowDeg_congr hnone_b0 (fun _ _ => rfl)
            have ht_b0 : HTree.hollowDeg b0 t = HTree.hollowDeg cur t :=
              HTree.hollowDeg_congr hnone_b0 (fun _ _ => rfl)
            have hcons : forestHollowDeg cur (t :: rest) = HTree.hollowDeg cur t + forestHollowDeg cur rest := by
              simp [forestHollowDeg]
            omega
          · have hb0_c : b0.cost = s2.cost + 1 := rfl
            omega
      obtain ⟨s3, L1, A1, hs3_run, hs3_idx, hs3_rlen, hs3_rt, hs3_remv, hs3_L, hs3_A, hs3_Lle,
        hs3_perm, hs3_hd, hs3_cost, hs3_df⟩ := hbranch
      have hs3_gm := hs3_df.graphMem gm
      have hidx_cap : idx + 1 < s3.cap := by
        have := hs3_gm.cap_bounds; simp only [List.length_cons] at hsum; omega
      have hs3_c1 : 1 < s3.cap := by have := hs3_gm.cap_bounds; omega
      let s4 := (s3.setW "idx" (idx + 1)).charge 1
      have hs4_run : Runs (Stmt.wset "idx" (wv "idx" +ʷ wl 1)) s3 s4 :=
        Runs.wset (evalW_add (by simp [wv, hs3_idx]) (evalW_lit hs3_c1) hidx_cap)
      have hbody : Runs _ s1 s4 := Runs.seq hs2 (Runs.seq hs3_run hs4_run)
      have hs4_df : DeleteLoopFrame st s4 :=
        hs3_df.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [s4, State.charge, State.setW],
          fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      have hnone_s4 : s4.w "NONE" = s3.w "NONE" := by simp [s4, State.charge, State.setW]
      have hnf_s4 : s3.w "nextFree" ≤ s4.w "nextFree" := by simp [s4, State.charge, State.setW]
      have hnd_s3 : ((forestNodes L1 ++ forestNodes A1) ++ forestNodes rest).Nodup := hnd.perm hs3_perm.symm
      obtain ⟨res, L', A', hrec_run, hres_L, hres_A, hres_perm, hres_hd, hres_Lle, hres_cost, hres_df⟩ :=
        ih s4 (idx + 1) L1 A1
          (by simp [s4, State.charge, State.setW])
          (by simp [s4, State.charge, State.setW, hs3_rlen]; omega)
          (by simp only [List.length_cons] at hsum; omega)
          hs3_rt
          (fun r hr => (hs3_remv r hr).congr ((List.nodup_flatMap.mp (List.nodup_append.mp hnd_s3).2.1).1 r hr)
            hnone_s4 hnf_s4 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
          ⟨by simp [s4, State.charge, State.setW, hs3_L.len_eq], hs3_L.entries,
            fun r hr => by
              obtain ⟨b, hb⟩ := hs3_L.valid r hr
              exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp hnd_s3).1).1).1 r hr)
                hnone_s4 hnf_s4 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
            fun r hr => by simpa [s4, State.charge, State.setW] using hs3_L.hollow r hr⟩
          ⟨fun r hr => (hs3_A.valid r hr).congr ((List.nodup_flatMap.mp hs3_A.nodup).1 r hr)
              hnone_s4 hnf_s4 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
            fun r hr => by simpa [s4, State.charge, State.setW] using hs3_A.full r hr,
            hs3_A.nodup,
            fun r hr => by simpa [s4, State.charge, State.setW] using hs3_A.ranks_lt r hr,
            hs3_A.ranks_nodup,
            fun i hi => by
              have hi' : i < s3.w "maxRankCap" := by simpa [s4, State.charge, State.setW] using hi
              simpa [s4, State.charge, State.setW] using hs3_A.slots i hi'⟩
          hs3_Lle hs3_perm
          (by
            have h1 := forestHollowDeg_congr (F := L1) hnone_s4 (fun _ _ => rfl)
            have h2 := forestHollowDeg_congr (F := A1) hnone_s4 (fun _ _ => rfl)
            have h3 := forestHollowDeg_congr (F := rest) hnone_s4 (fun _ _ => rfl)
            omega)
          hs4_df
      refine ⟨res, L', A', Runs.while_step hcond (by omega) hbody hrec_run,
        hres_L, hres_A, hres_perm, hres_hd, hres_Lle, ?_, hres_df⟩
      have hc1' : s1.cost = cur.cost + 1 := rfl
      have hc2' : s2.cost = s1.cost + 1 := rfl
      have hc4' : s4.cost = s3.cost + 1 := rfl
      simp only [List.length_cons]
      omega
  -- Run loop from `st0`, then `rootsLen := 0`
  have hst0_df : DeleteLoopFrame st st0 :=
    ⟨rfl, fun _ => rfl, fun _ => rfl,
     fun r hr => by
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
       rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [st0, State.charge, State.setW],
     fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hnone0 : st0.w "NONE" = st.w "NONE" := by simp [st0, State.charge, State.setW]
  have hnf0 : st.w "nextFree" ≤ st0.w "nextFree" := by simp [st0, State.charge, State.setW]
  obtain ⟨st_mid, L1, A1, hloop_run, hL1, hA1, hperm1, hhd1, hL1_le, hcost1, hdf1⟩ :=
    hloop F st0 0 [] []
      (by simp [st0, State.charge, State.setW])
      (by simp [st0, State.charge, State.setW, hrlen])
      (by omega)
      (by intro j hj; simpa [st0, State.charge, State.setW] using hroots j hj)
      (fun r hr => (hvalid r hr).congr ((List.nodup_flatMap.mp hnd).1 r hr)
        hnone0 hnf0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
      (StackInv.empty (by simp [st0, State.charge, State.setW, hL0]))
      (BucketsInv.empty (fun i hi => by
        have hi' : i < st.w "maxRankCap" := by simpa [st0, State.charge, State.setW] using hi
        rcases hA0.slots i hi' with ⟨t, ht, _, _⟩ | ⟨_, hAt⟩
        · simp at ht
        · simpa [st0, State.charge, State.setW] using hAt))
      (by simp)
      (by simp [forestNodes])
      (by
        have hF0 := forestHollowDeg_congr (F := F) hnone0 (fun _ _ => rfl)
        have hnil : forestHollowDeg st0 [] = 0 := rfl
        omega)
      hst0_df
  have hmid_c1 : 0 < st_mid.cap := by have := (hdf1.graphMem gm).cap_bounds; omega
  let st1 := (st_mid.setW "rootsLen" 0).charge 1
  have hstep_end : Runs (Stmt.wset "rootsLen" (wl 0)) st_mid st1 :=
    Runs.wset (evalW_lit hmid_c1)
  have hnone1 : st1.w "NONE" = st_mid.w "NONE" := by simp [st1, State.charge, State.setW]
  have hnf1 : st_mid.w "nextFree" ≤ st1.w "nextFree" := by simp [st1, State.charge, State.setW]
  have hnd1 : (forestNodes L1 ++ forestNodes A1).Nodup := hnd.perm hperm1.symm
  refine ⟨st1, L1, A1, Runs.seq hstep0 (Runs.seq hloop_run hstep_end),
    ⟨by simp [st1, State.charge, State.setW, hL1.len_eq], hL1.entries,
      fun r hr => by
        obtain ⟨b, hb⟩ := hL1.valid r hr
        exact ⟨b, hb.congr ((List.nodup_flatMap.mp (List.nodup_append.mp hnd1).1).1 r hr)
          hnone1 hnf1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)⟩,
      fun r hr => by simpa [st1, State.charge, State.setW] using hL1.hollow r hr⟩,
    ⟨fun r hr => (hA1.valid r hr).congr ((List.nodup_flatMap.mp hA1.nodup).1 r hr)
        hnone1 hnf1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl),
      fun r hr => by simpa [st1, State.charge, State.setW] using hA1.full r hr,
      hA1.nodup,
      fun r hr => by simpa [st1, State.charge, State.setW] using hA1.ranks_lt r hr,
      hA1.ranks_nodup,
      fun i hi => by
        have hi' : i < st_mid.w "maxRankCap" := by simpa [st1, State.charge, State.setW] using hi
        simpa [st1, State.charge, State.setW] using hA1.slots i hi'⟩,
    by simp [st1, State.charge, State.setW],
    hperm1,
    by
      have h1 := forestHollowDeg_congr (F := L1) hnone1 (fun _ _ => rfl)
      have h2 := forestHollowDeg_congr (F := A1) hnone1 (fun _ _ => rfl)
      omega,
    hL1_le,
    by
      have hc0 : st0.cost = st.cost + 1 := rfl
      have hc1' : st1.cost = st_mid.cost + 1 := rfl
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hcost1
      omega,
    hdf1.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [st1, State.charge, State.setW],
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

end HollowSSSP
