import Submission.HeapState

/-!
Rank-bucket invariant (`BucketsInv`) and exact big-step semantics + link-count accounting
for `Code.stmtRankedInsert`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped NNReal

/-- Rank-bucket invariant for array `A[0..maxRankCap-1]` holding full root trees `A : List HTree`
    of pairwise distinct ranks `< maxRankCap`. -/
structure BucketsInv (st : Memory) (A : List HTree) : Prop where
  valid : ∀ t ∈ A, HTree.Valid st true t
  full : ∀ t ∈ A, st.wa "item" t.root ≠ st.w "NONE"
  nodup : (forestNodes A).Nodup
  ranks_lt : ∀ t ∈ A, st.wa "rank" t.root < st.w "maxRankCap"
  ranks_nodup : (A.map (fun t => st.wa "rank" t.root)).Nodup
  slots : ∀ i < st.w "maxRankCap",
    (∃ t ∈ A, st.wa "rank" t.root = i ∧ st.wa "A" i = t.root) ∨
    ((∀ t ∈ A, st.wa "rank" t.root ≠ i) ∧ st.wa "A" i = st.w "NONE")

theorem BucketsInv.empty {st : Memory}
    (hA : ∀ i < st.w "maxRankCap", st.wa "A" i = st.w "NONE") :
    BucketsInv st [] where
  valid := by simp
  full := by simp
  nodup := by simp [forestNodes]
  ranks_lt := by simp
  ranks_nodup := by simp
  slots i hi := Or.inr ⟨by simp, hA i hi⟩

theorem BucketsInv.slot_lt_none {G : Graph} {st : Memory} {A : List HTree}
    (gm : GraphMem G st) (hb : BucketsInv st A) (hnf : st.w "nextFree" ≤ G.n + G.m)
    {r : ℕ} (hr : r < st.w "maxRankCap") :
    (st.wa "A" r < st.w "NONE" ↔ ∃ t ∈ A, st.wa "rank" t.root = r ∧ st.wa "A" r = t.root) ∧
    (st.wa "A" r = st.w "NONE" ↔ ∀ t ∈ A, st.wa "rank" t.root ≠ r) := by
  rcases hb.slots r hr with ⟨t, ht, hrt, hAt⟩ | ⟨hnone, hAt⟩
  · have hlt : t.root < st.w "nextFree" := (hb.valid t ht).mem_lt t.root_mem_nodes
    have hltN : st.wa "A" r < st.w "NONE" := by rw [hAt, gm.w_NONE]; omega
    constructor
    · exact ⟨fun _ => ⟨t, ht, hrt, hAt⟩, fun _ => hltN⟩
    · constructor
      · intro h; omega
      · intro hall; exact (hall t ht hrt).elim
  · constructor
    · constructor
      · intro h; omega
      · rintro ⟨t, ht, hrt, _⟩; exact (hnone t ht hrt).elim
    · exact ⟨fun _ => hnone, fun _ => hAt⟩

/-- Frame predicate describing what `stmtRankedInsert` may modify: only `A`, `next`, `child`,
    `isRoot`, `rank` (the latter four only inside `S`), and scratch registers `x`, `rx`, `y`, `cmp`. -/
structure RankedFrame (S : List ℕ) (s t : Memory) : Prop where
  cap_eq : t.cap = s.cap
  wlen_eq : ∀ a, t.wlen a = s.wlen a
  vlen_eq : ∀ a, t.vlen a = s.vlen a
  w_eq : ∀ r, r ∉ (["x", "rx", "y", "cmp"] : List String) → t.w r = s.w r
  v_eq : ∀ r, t.v r = s.v r
  va_eq : ∀ a i, t.va a i = s.va a i
  wa_other : ∀ a, a ∉ (["A", "next", "child", "isRoot", "rank"] : List String) → ∀ i, t.wa a i = s.wa a i
  wa_outside : ∀ a ∈ (["next", "child", "isRoot", "rank"] : List String), ∀ u, u ∉ S → t.wa a u = s.wa a u

theorem RankedFrame.refl (S : List ℕ) (s : Memory) : RankedFrame S s s where
  cap_eq := rfl
  wlen_eq _ := rfl
  vlen_eq _ := rfl
  w_eq _ _ := rfl
  v_eq _ := rfl
  va_eq _ _ := rfl
  wa_other _ _ _ := rfl
  wa_outside _ _ _ _ := rfl

theorem RankedFrame.trans {S : List ℕ} {s r t : Memory}
    (h1 : RankedFrame S s r) (h2 : RankedFrame S r t) : RankedFrame S s t where
  cap_eq := h2.cap_eq.trans h1.cap_eq
  wlen_eq a := (h2.wlen_eq a).trans (h1.wlen_eq a)
  vlen_eq a := (h2.vlen_eq a).trans (h1.vlen_eq a)
  w_eq x hx := (h2.w_eq x hx).trans (h1.w_eq x hx)
  v_eq x := (h2.v_eq x).trans (h1.v_eq x)
  va_eq a i := (h2.va_eq a i).trans (h1.va_eq a i)
  wa_other a ha i := (h2.wa_other a ha i).trans (h1.wa_other a ha i)
  wa_outside a ha u hu := (h2.wa_outside a ha u hu).trans (h1.wa_outside a ha u hu)

theorem RankedFrame.graphMem {G : Graph} {S : List ℕ} {s t : Memory}
    (gm : GraphMem G s) (rf : RankedFrame S s t) : GraphMem G t :=
  gm.frame rf.cap_eq
    (fun r hr => rf.w_eq r (by intro hm; simp at hr hm; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hm))
    rf.wlen_eq rf.vlen_eq
    (fun a ha i => rf.wa_other a (by intro hm; simp at ha hm; rcases ha with rfl|rfl|rfl|rfl <;> simp at hm) i)
    (fun i => rf.va_eq "w" i)

/-- Exact big-step specification of `Code.stmtRankedInsert`:
    Given a valid full root `tx` disjoint from valid rank-bucket trees `A`,
    `stmtRankedInsert` performs `k` links and terminates with `BucketsInv st' A'` where:
    - `A'.length + k = A.length + 1`
    - `(forestNodes A').Perm (tx.nodes ++ forestNodes A)`
    - `forestHollowDeg st' A' = HTree.hollowDeg st tx + forestHollowDeg st A`
    - `st'.cost ≤ st.cost + 16 * k + 5`
    - `RankedFrame (tx.nodes ++ forestNodes A) st st'`. -/
theorem run_rankedInsert {G : Graph} {st : Memory} {tx : HTree} {A : List HTree}
    (gm : GraphMem G st)
    (hnf : st.w "nextFree" ≤ G.n + G.m)
    (hx : st.w "x" = tx.root)
    (hvx : HTree.Valid st true tx)
    (hfx : st.wa "item" tx.root ≠ st.w "NONE")
    (hb : BucketsInv st A)
    (hnd : (tx.nodes ++ forestNodes A).Nodup)
    (hsz : tx.size + forestSize A ≤ G.n + G.m) :
    ∃ (st' : Memory) (A' : List HTree) (k : ℕ),
      Runs stmtRankedInsert st st' ∧
      BucketsInv st' A' ∧
      A'.length + k = A.length + 1 ∧
      (forestNodes A').Perm (tx.nodes ++ forestNodes A) ∧
      forestHollowDeg st' A' = HTree.hollowDeg st tx + forestHollowDeg st A ∧
      st'.cost ≤ st.cost + 16 * k + 5 ∧
      RankedFrame (tx.nodes ++ forestNodes A) st st' := by
  let S := tx.nodes ++ forestNodes A
  have hcap := gm.cap_bounds
  have h1cap : 1 < st.cap := by omega
  -- Step 1: `rx := rank[x]`
  have hx_lt : tx.root < st.wlen "rank" := by
    rw [gm.len_rank]
    have := hvx.mem_lt tx.root_mem_nodes
    omega
  have hr_eval : evalW st (wld "rank" (wv "x")) = some (st.wa "rank" tx.root) := by
    rw [wld, wv, evalW_load (evalW_var st "x") (hx ▸ hx_lt), hx]
  let st0 := (st.setW "rx" (st.wa "rank" tx.root)).charge 1
  have hstep0 : Runs (Stmt.wset "rx" (wld "rank" (wv "x"))) st st0 := Runs.wset hr_eval
  -- Loop invariant parameterized by remaining bucket count `m = curA.length`
  let loopBody : Stmt := seqList [
    Stmt.wset "y" (wld "A" (wv "rx")),
    Stmt.wstore "A" (wv "rx") (wv "NONE"),
    Stmt.vle "cmp" (vld "key" (wv "x")) (vld "key" (wv "y")),
    Stmt.ite (wv "cmp")
      (seqList [
        Stmt.wstore "next" (wv "y") (wld "child" (wv "x")),
        Stmt.wstore "child" (wv "x") (wv "y"),
        Stmt.wstore "isRoot" (wv "y") (wl 0),
        Stmt.wstore "rank" (wv "x") (wv "rx" +ʷ wl 1)
      ])
      (seqList [
        Stmt.wstore "next" (wv "x") (wld "child" (wv "y")),
        Stmt.wstore "child" (wv "y") (wv "x"),
        Stmt.wstore "isRoot" (wv "x") (wl 0),
        Stmt.wstore "rank" (wv "y") (wv "rx" +ʷ wl 1),
        Stmt.wset "x" (wv "y")
      ]),
    Stmt.wset "rx" (wld "rank" (wv "x"))
  ]
  have hloop : ∀ (n : ℕ) (cur : Memory) (cx : HTree) (curA : List HTree),
      curA.length ≤ n →
      GraphMem G cur →
      cur.w "nextFree" = st.w "nextFree" →
      cur.w "x" = cx.root →
      cur.w "rx" = cur.wa "rank" cx.root →
      HTree.Valid cur true cx →
      cur.wa "item" cx.root ≠ cur.w "NONE" →
      BucketsInv cur curA →
      (cx.nodes ++ forestNodes curA).Perm S →
      HTree.hollowDeg cur cx + forestHollowDeg cur curA =
        HTree.hollowDeg st tx + forestHollowDeg st A →
      RankedFrame S st cur →
      ∃ (mid res : Memory) (resA : List HTree) (k : ℕ),
        Runs (Stmt.while (wld "A" (wv "rx") <ʷ wv "NONE") loopBody) cur mid ∧
        Runs (Stmt.wstore "A" (wv "rx") (wv "x")) mid res ∧
        BucketsInv res resA ∧
        resA.length + k = curA.length + 1 ∧
        (forestNodes resA).Perm S ∧
        forestHollowDeg res resA = HTree.hollowDeg st tx + forestHollowDeg st A ∧
        res.cost ≤ cur.cost + 16 * k + 2 ∧
        RankedFrame S st res := by
    intro n
    induction n with
    | zero =>
      intro cur cx curA hlen cgm cnf cx_eq crx_eq cvx cfx cb cperm chdeg crf
      have hcurA : curA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hcurA
      have cnd : cx.nodes.Nodup := by
        have h := hnd.perm cperm.symm
        simpa [forestNodes] using h
      have csz : cx.size ≤ G.n + G.m := by
        have h1 : cx.nodes.length = S.length := by simpa [forestNodes] using cperm.length_eq
        have h2 : S.length = tx.size + forestSize A := by
          simp [S, List.length_append, HTree.length_nodes, length_forestNodes]
        rw [← HTree.length_nodes, h1, h2]; exact hsz
      have hrx_lt : cur.wa "rank" cx.root < cur.w "maxRankCap" := by
        have := cgm.rank_succ_lt_maxRankCap cvx csz; omega
      have hArx : cur.wa "A" (cur.wa "rank" cx.root) = cur.w "NONE" :=
        ((cb.slot_lt_none cgm (cnf ▸ hnf) hrx_lt).2).mpr (by simp)
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hcond : evalW cur (wld "A" (wv "rx") <ʷ wv "NONE") = some 0 := by
        have hload : evalW cur (wld "A" (wv "rx")) = some (cur.wa "A" (cur.wa "rank" cx.root)) := by
          rw [wld, wv, evalW_load (evalW_var cur "rx") (by rw [crx_eq, cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt), crx_eq]
        change evalW cur (WExpr.lt (wld "A" (wv "rx")) (WExpr.var "NONE")) = some 0
        rw [evalW_lt hload (evalW_var cur "NONE") hc1, hArx]
        simp
      let cur1 := cur.charge 1
      have hw : Runs (Stmt.while (wld "A" (wv "rx") <ʷ wv "NONE") loopBody) cur cur1 := Runs.while_stop hcond
      let res := (cur1.storeW "A" (cur.wa "rank" cx.root) cx.root).charge 1
      have hstA : Runs (Stmt.wstore "A" (wv "rx") (wv "x")) cur1 res :=
        Runs.wstore (by simp [cur1, wv, State.charge, crx_eq])
          (by simp [cur1, wv, State.charge, cx_eq])
          (by rw [show cur1.wlen "A" = cur.wlen "A" from rfl, cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt)
      refine ⟨cur1, res, [cx], 0, hw, hstA, ?_, by simp, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          simp only [List.mem_singleton] at ht; subst ht
          exact cvx.congr cnd rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact cfx
        · simpa [forestNodes] using cnd
        · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hrx_lt
        · simp
        · intro i hi
          by_cases hri : cur.wa "rank" cx.root = i
          · exact Or.inl ⟨cx, by simp, hri, by simp [res, cur1, State.charge, State.storeW, hri]⟩
          · refine Or.inr ⟨by simp [res, cur1, State.charge, State.storeW, hri], ?_⟩
            have hAi : cur.wa "A" i = cur.w "NONE" :=
              ((cb.slot_lt_none cgm (cnf ▸ hnf) hi).2).mpr (by simp)
            simp [res, cur1, State.charge, State.storeW, Ne.symm hri, hAi]
      · simpa [forestNodes] using cperm
      · have h1 : HTree.hollowDeg res cx = HTree.hollowDeg cur cx :=
          HTree.hollowDeg_congr rfl (fun _ _ => by simp [res, cur1, State.charge, State.storeW])
        simp only [forestHollowDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at chdeg ⊢
        omega
      · have hc : res.cost = cur.cost + 2 := rfl
        omega
      · refine crf.trans ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
          fun _ _ => rfl, ?_, ?_⟩
        · intro a ha i; simp [res, cur1, State.charge, State.storeW, show a ≠ "A" by intro h; subst h; simp at ha]
        · intro a ha u _; simp [res, cur1, State.charge, State.storeW, show a ≠ "A" by intro h; subst h; simp at ha]
    | succ n ih =>
      intro cur cx curA hlen cgm cnf cx_eq crx_eq cvx cfx cb cperm chdeg crf
      have cnd_all : (cx.nodes ++ forestNodes curA).Nodup := hnd.perm cperm.symm
      have cnd_x : cx.nodes.Nodup := (List.nodup_append.mp cnd_all).1
      have csz_all : cx.size + forestSize curA ≤ G.n + G.m := by
        have h1 : (cx.nodes ++ forestNodes curA).length = S.length := cperm.length_eq
        have h2 : S.length = tx.size + forestSize A := by
          simp [S, List.length_append, HTree.length_nodes, length_forestNodes]
        rw [List.length_append, HTree.length_nodes, length_forestNodes] at h1
        omega
      have hrx_lt : cur.wa "rank" cx.root < cur.w "maxRankCap" := by
        have := cgm.rank_succ_lt_maxRankCap cvx (by omega); omega
      have hc1 : 1 < cur.cap := by have := cgm.cap_bounds; omega
      have hA_load : evalW cur (wld "A" (wv "rx")) = some (cur.wa "A" (cur.wa "rank" cx.root)) := by
        rw [wld, wv, evalW_load (evalW_var cur "rx") (by rw [crx_eq, cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt), crx_eq]
      rcases cb.slots (cur.wa "rank" cx.root) hrx_lt with ⟨cy, hcy_mem, hcy_rk, hA_eq⟩ | ⟨hno_rk, hA_eq⟩
      · -- Occupied bucket `A[rx] = cy.root`: perform one link and recurse!
        have hcy_lt_nf : cy.root < cur.w "nextFree" := (cb.valid cy hcy_mem).mem_lt cy.root_mem_nodes
        have hcy_lt_none : cy.root < cur.w "NONE" := by rw [cgm.w_NONE]; omega
        have hcond : evalW cur (wld "A" (wv "rx") <ʷ wv "NONE") = some 1 := by
          change evalW cur (WExpr.lt (wld "A" (wv "rx")) (WExpr.var "NONE")) = some 1
          rw [evalW_lt hA_load (evalW_var cur "NONE") hc1, hA_eq]
          simp [hcy_lt_none]
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hcy_mem
        let restA := pre ++ post
        have hperm_A : List.Perm (forestNodes (pre ++ cy :: post)) (cy.nodes ++ forestNodes restA) := by
          simp only [forestNodes, restA, List.flatMap_append, List.flatMap_cons]
          have h1 : pre.flatMap HTree.nodes ++ (cy.nodes ++ post.flatMap HTree.nodes) =
              (pre.flatMap HTree.nodes ++ cy.nodes) ++ post.flatMap HTree.nodes := by
            simp [List.append_assoc]
          have h2 : List.Perm ((pre.flatMap HTree.nodes ++ cy.nodes) ++ post.flatMap HTree.nodes)
              ((cy.nodes ++ pre.flatMap HTree.nodes) ++ post.flatMap HTree.nodes) :=
            List.Perm.append_right _ List.perm_append_comm
          have h3 : (cy.nodes ++ pre.flatMap HTree.nodes) ++ post.flatMap HTree.nodes =
              cy.nodes ++ (pre.flatMap HTree.nodes ++ post.flatMap HTree.nodes) := by
            simp [List.append_assoc]
          rw [h1, ← h3]
          exact h2
        have hnd_xy_rest : ((cx.nodes ++ cy.nodes) ++ forestNodes restA).Nodup := by
          have hp : List.Perm (cx.nodes ++ forestNodes (pre ++ cy :: post)) ((cx.nodes ++ cy.nodes) ++ forestNodes restA) := by
            simpa [List.append_assoc] using List.Perm.append_left cx.nodes hperm_A
          exact cnd_all.perm hp
        have hnd_xy : (cx.nodes ++ cy.nodes).Nodup := (List.nodup_append.mp hnd_xy_rest).1
        have hdisj_rest : ∀ u ∈ cx.nodes ++ cy.nodes, u ∉ forestNodes restA := by
          intro u hu hr
          exact (List.nodup_append.mp hnd_xy_rest).2.2 u hu u hr rfl
        have hcx_lt_node : cx.root < cur.w "nodeCap" := by
          have := cvx.mem_lt cx.root_mem_nodes; rw [cgm.w_nodeCap]; omega
        have hcy_lt_node : cy.root < cur.w "nodeCap" := by
          rw [cgm.w_nodeCap]; omega
        have hrx_succ_cap : cur.wa "rank" cx.root + 1 < cur.cap := by
          have := cgm.cap_bounds; rw [cgm.w_maxRankCap] at hrx_lt; omega
        -- Execute body of while loop
        let s1 := cur.charge 1
        let s2 := (s1.setW "y" cy.root).charge 1
        have hs2 : Runs (Stmt.wset "y" (wld "A" (wv "rx"))) s1 s2 :=
          Runs.wset (by
            have hld := evalW_load (s := s1) (arr := "A") (evalW_var s1 "rx")
              (by show s1.w "rx" < s1.wlen "A"; rw [show s1.w "rx" = cur.wa "rank" cx.root from crx_eq, show s1.wlen "A" = cur.wlen "A" from rfl, cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt)
            simpa [wld, wv, s1, State.charge, crx_eq, hA_eq] using hld)
        let s3 := (s2.storeW "A" (cur.wa "rank" cx.root) (cur.w "NONE")).charge 1
        have hs3 : Runs (Stmt.wstore "A" (wv "rx") (wv "NONE")) s2 s3 :=
          Runs.wstore (by simp [s2, s1, wv, State.charge, State.setW, crx_eq])
            (by simp [s2, s1, wv, State.charge, State.setW])
            (by show cur.wa "rank" cx.root < cur.wlen "A"; rw [cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt)
        let bit := if cur.va "key" cx.root ≤ cur.va "key" cy.root then 1 else 0
        let s4 := (s3.setW "cmp" bit).charge 1
        have hs4 : Runs (Stmt.vle "cmp" (vld "key" (wv "x")) (vld "key" (wv "y"))) s3 s4 :=
          Runs.vle
            (by
              have hld := evalV_load (s := s3) (arr := "key") (e := wv "x") (i := cx.root)
                (by simp [s3, s2, s1, wv, State.charge, State.storeW, State.setW, cx_eq])
                (by show cx.root < cur.vlen "key"; rw [cgm.len_key, ← cgm.w_nodeCap]; exact hcx_lt_node)
              simpa [vld, s3, s2, s1, State.charge, State.storeW, State.setW] using hld)
            (by
              have hld := evalV_load (s := s3) (arr := "key") (e := wv "y") (i := cy.root)
                (by simp [s3, s2, wv, State.charge, State.storeW, State.setW])
                (by show cy.root < cur.vlen "key"; rw [cgm.len_key, ← cgm.w_nodeCap]; exact hcy_lt_node)
              simpa [vld, s3, s2, s1, State.charge, State.storeW, State.setW] using hld)
            hc1
        -- Both branches of `ite (wv "cmp")` unify to `(nextSt, newX)`!
        have hbranch : ∃ (s5 : Memory) (newX : HTree),
            Runs (Stmt.ite (wv "cmp")
              (seqList [
                Stmt.wstore "next" (wv "y") (wld "child" (wv "x")),
                Stmt.wstore "child" (wv "x") (wv "y"),
                Stmt.wstore "isRoot" (wv "y") (wl 0),
                Stmt.wstore "rank" (wv "x") (wv "rx" +ʷ wl 1)
              ])
              (seqList [
                Stmt.wstore "next" (wv "x") (wld "child" (wv "y")),
                Stmt.wstore "child" (wv "y") (wv "x"),
                Stmt.wstore "isRoot" (wv "x") (wl 0),
                Stmt.wstore "rank" (wv "y") (wv "rx" +ʷ wl 1),
                Stmt.wset "x" (wv "y")
              ])) s4 s5 ∧
            s5.w "x" = newX.root ∧
            s5.wa "rank" newX.root = cur.wa "rank" cx.root + 1 ∧
            HTree.Valid s5 true newX ∧
            s5.wa "item" newX.root ≠ s5.w "NONE" ∧
            newX.nodes.Perm (cx.nodes ++ cy.nodes) ∧
            HTree.hollowDeg s5 newX = HTree.hollowDeg cur cx + HTree.hollowDeg cur cy ∧
            s5.cost ≤ s4.cost + 6 ∧
            (∀ i, s5.wa "A" i = s3.wa "A" i) ∧
            (∀ a ∈ (["next", "child", "isRoot", "rank"] : List String), ∀ u, u ≠ cx.root → u ≠ cy.root → s5.wa a u = cur.wa a u) ∧
            RankedFrame S cur s5 := by
          have hS_xy : ∀ u ∈ cx.nodes ++ cy.nodes, u ∈ S := fun u hu =>
            cperm.subset (by
              have hp : List.Perm (cx.nodes ++ forestNodes (pre ++ cy :: post)) ((cx.nodes ++ cy.nodes) ++ forestNodes restA) := by
                simpa [List.append_assoc] using List.Perm.append_left cx.nodes hperm_A
              exact hp.symm.subset (List.mem_append_left _ hu))
          have hcx_S : cx.root ∈ S := hS_xy cx.root (List.mem_append_left _ cx.root_mem_nodes)
          have hcy_S : cy.root ∈ S := hS_xy cy.root (List.mem_append_right _ cy.root_mem_nodes)
          by_cases hkle : cur.va "key" cx.root ≤ cur.va "key" cy.root
          · -- True branch: `x` wins
            have hbit : bit = 1 := by simp [bit, hkle]
            let b0 := s4.charge 1
            let b1 := (b0.storeW "next" cy.root (cur.wa "child" cx.root)).charge 1
            let b2 := (b1.storeW "child" cx.root cy.root).charge 1
            let b3 := (b2.storeW "isRoot" cy.root 0).charge 1
            let b4 := (b3.storeW "rank" cx.root (cur.wa "rank" cx.root + 1)).charge 1
            have hb1 : Runs (Stmt.wstore "next" (wv "y") (wld "child" (wv "x"))) b0 b1 :=
              Runs.wstore (by simp [b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
                (by
                  have hld := evalW_load (s := b0) (arr := "child") (evalW_var b0 "x")
                    (by show b0.w "x" < cur.wlen "child"; simp [b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, cx_eq, cgm.len_child, ← cgm.w_nodeCap, hcx_lt_node])
                  simpa [wld, wv, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, cx_eq] using hld)
                (by show cy.root < cur.wlen "next"; rw [cgm.len_next, ← cgm.w_nodeCap]; exact hcy_lt_node)
            have hb2 : Runs (Stmt.wstore "child" (wv "x") (wv "y")) b1 b2 :=
              Runs.wstore (by simp [b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, cx_eq])
                (by simp [b1, b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
                (by show cx.root < cur.wlen "child"; rw [cgm.len_child, ← cgm.w_nodeCap]; exact hcx_lt_node)
            have hb3 : Runs (Stmt.wstore "isRoot" (wv "y") (wl 0)) b2 b3 :=
              Runs.wstore (by simp [b2, b1, b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
                (evalW_lit (by show 0 < cur.cap; omega))
                (by show cy.root < cur.wlen "isRoot"; rw [cgm.len_isRoot, ← cgm.w_nodeCap]; exact hcy_lt_node)
            have hb4 : Runs (Stmt.wstore "rank" (wv "x") (wv "rx" +ʷ wl 1)) b3 b4 :=
              Runs.wstore (by simp [b3, b2, b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, cx_eq])
                (evalW_add (by simp [b3, b2, b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, crx_eq])
                  (evalW_lit hc1) hrx_succ_cap)
                (by show cx.root < cur.wlen "rank"; rw [cgm.len_rank, ← cgm.w_nodeCap]; exact hcx_lt_node)
            let newX : HTree := .node cx.root (cy :: cx.children)
            have hv_raw := cvx.link_left (cb.valid cy hcy_mem) hnd_xy cfx hcy_rk hkle
            have hv_b4 : HTree.Valid b4 true newX := by
              have hnd_new : newX.nodes.Nodup := by
                cases cx with
                | node x csx =>
                  have hp : List.Perm (HTree.node x (cy :: csx)).nodes ((HTree.node x csx).nodes ++ cy.nodes) := by
                    simp only [HTree.nodes, List.flatMap_cons]
                    exact List.Perm.cons x List.perm_append_comm
                  exact hnd_xy.perm hp.symm
              exact hv_raw.congr hnd_new rfl le_rfl
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ _ => rfl)
            refine ⟨b4, newX, Runs.ite_true (c := wv "cmp") (k := 1)
              (by simp [s4, wv, State.charge, State.setW, hbit]) (by omega)
              (Runs.seq hb1 (Runs.seq hb2 (Runs.seq hb3 hb4))), ?_, ?_, hv_b4, cfx, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, cx_eq, newX]
            · simp [b4, State.charge, State.storeW, newX]
            · cases cx with
              | node x csx =>
                simp only [newX, HTree.root_node, HTree.children_node, HTree.nodes, List.flatMap_cons]
                exact List.Perm.cons x List.perm_append_comm
            · cases cx with
              | node x csx =>
                simp only [newX, HTree.root_node, HTree.children_node, HTree.hollowDeg,
                  List.map_cons, List.sum_cons]
                have hcx_f : b4.wa "item" x ≠ b4.w "NONE" := cfx
                have hcx_f0 : cur.wa "item" x ≠ cur.w "NONE" := cfx
                have hcy_hd : HTree.hollowDeg b4 cy = HTree.hollowDeg cur cy :=
                  HTree.hollowDeg_congr rfl (fun _ _ => rfl)
                have hcsx_hd : csx.map (HTree.hollowDeg b4) = csx.map (HTree.hollowDeg cur) :=
                  List.map_congr_left fun _ _ => HTree.hollowDeg_congr rfl (fun _ _ => rfl)
                simp only [hcy_hd, hcsx_hd]
                split_ifs <;> omega
            · simp [b4, b3, b2, b1, b0, State.charge, State.storeW]
            · intro i; rfl
            · intro a ha u hux huy
              have hneA : a ≠ "A" := by rintro rfl; simp at ha
              simp [b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hux, huy, hneA]
            · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
              · intro r hr; simp [b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW]; aesop
              · intro a ha i; simp [b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW]; aesop
              · intro a ha u hu
                have hneA : a ≠ "A" := by rintro rfl; simp at ha
                have hne_x : u ≠ cx.root := fun h => hu (h ▸ hcx_S)
                have hne_y : u ≠ cy.root := fun h => hu (h ▸ hcy_S)
                simp [b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x, hne_y, hneA]
          · -- False branch: `y` wins
            have hbit : bit = 0 := by simp [bit, hkle]
            have hkle' : cur.va "key" cy.root ≤ cur.va "key" cx.root := le_of_not_ge hkle
            let b0 := s4.charge 1
            let b1 := (b0.storeW "next" cx.root (cur.wa "child" cy.root)).charge 1
            let b2 := (b1.storeW "child" cy.root cx.root).charge 1
            let b3 := (b2.storeW "isRoot" cx.root 0).charge 1
            let b4 := (b3.storeW "rank" cy.root (cur.wa "rank" cx.root + 1)).charge 1
            let b5 := (b4.setW "x" cy.root).charge 1
            have hb1 : Runs (Stmt.wstore "next" (wv "x") (wld "child" (wv "y"))) b0 b1 :=
              Runs.wstore (by simp [b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, cx_eq])
                (by
                  have hld := evalW_load (s := b0) (arr := "child") (evalW_var b0 "y")
                    (by show b0.w "y" < cur.wlen "child"; simp [b0, s4, s3, s2, State.charge, State.setW, State.storeW, cgm.len_child, ← cgm.w_nodeCap, hcy_lt_node])
                  simpa [wld, wv, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW] using hld)
                (by show cx.root < cur.wlen "next"; rw [cgm.len_next, ← cgm.w_nodeCap]; exact hcx_lt_node)
            have hb2 : Runs (Stmt.wstore "child" (wv "y") (wv "x")) b1 b2 :=
              Runs.wstore (by simp [b1, b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
                (by simp [b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, cx_eq])
                (by show cy.root < cur.wlen "child"; rw [cgm.len_child, ← cgm.w_nodeCap]; exact hcy_lt_node)
            have hb3 : Runs (Stmt.wstore "isRoot" (wv "x") (wl 0)) b2 b3 :=
              Runs.wstore (by simp [b2, b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, cx_eq])
                (evalW_lit (by show 0 < cur.cap; omega))
                (by show cx.root < cur.wlen "isRoot"; rw [cgm.len_isRoot, ← cgm.w_nodeCap]; exact hcx_lt_node)
            have hb4 : Runs (Stmt.wstore "rank" (wv "y") (wv "rx" +ʷ wl 1)) b3 b4 :=
              Runs.wstore (by simp [b3, b2, b1, b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
                (evalW_add (by simp [b3, b2, b1, b0, s4, s3, s2, s1, wv, State.charge, State.setW, State.storeW, crx_eq])
                  (evalW_lit hc1) hrx_succ_cap)
                (by show cy.root < cur.wlen "rank"; rw [cgm.len_rank, ← cgm.w_nodeCap]; exact hcy_lt_node)
            have hb5 : Runs (Stmt.wset "x" (wv "y")) b4 b5 :=
              Runs.wset (by simp [b4, b3, b2, b1, b0, s4, s3, s2, wv, State.charge, State.setW, State.storeW])
            let newX : HTree := .node cy.root (cx :: cy.children)
            have hnd_yx : (cy.nodes ++ cx.nodes).Nodup := hnd_xy.perm List.perm_append_comm
            have hv_raw := (cb.valid cy hcy_mem).link_left cvx hnd_yx (cb.full cy hcy_mem) hcy_rk.symm hkle'
            have hv_b5 : HTree.Valid b5 true newX := by
              have hnd_new : newX.nodes.Nodup := by
                cases cy with
                | node y csy =>
                  have hp : List.Perm (HTree.node y (cx :: csy)).nodes ((HTree.node y csy).nodes ++ cx.nodes) := by
                    simp only [HTree.nodes, List.flatMap_cons]
                    exact List.Perm.cons y List.perm_append_comm
                  exact hnd_yx.perm hp.symm
              exact hv_raw.congr hnd_new rfl le_rfl
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun u _ => by simp [b5, b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hcy_rk])
                (fun _ _ => rfl) (fun _ _ _ => rfl)
            refine ⟨b5, newX, Runs.ite_false (c := wv "cmp")
              (by simp [s4, wv, State.charge, State.setW, hbit])
              (Runs.seq hb1 (Runs.seq hb2 (Runs.seq hb3 (Runs.seq hb4 hb5)))), ?_, ?_, hv_b5, cb.full cy hcy_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [b5, State.charge, State.setW, newX]
            · simp [b5, b4, State.charge, State.setW, State.storeW, newX]
            · cases cy with
              | node y csy =>
                simp only [newX, HTree.root_node, HTree.children_node, HTree.nodes, List.flatMap_cons]
                have h1 : (y :: (cx.nodes ++ csy.flatMap HTree.nodes)).Perm
                    ((y :: csy.flatMap HTree.nodes) ++ cx.nodes) := by
                  simpa [List.cons_append] using List.Perm.cons y (List.perm_append_comm (l₁ := cx.nodes) (l₂ := csy.flatMap HTree.nodes))
                exact h1.trans List.perm_append_comm
            · cases cy with
              | node y csy =>
                simp only [newX, HTree.root_node, HTree.children_node, HTree.hollowDeg,
                  List.map_cons, List.sum_cons]
                have hcy_f : b5.wa "item" y ≠ b5.w "NONE" := cb.full (.node y csy) hcy_mem
                have hcy_f0 : cur.wa "item" y ≠ cur.w "NONE" := cb.full (.node y csy) hcy_mem
                have hcx_hd : HTree.hollowDeg b5 cx = HTree.hollowDeg cur cx :=
                  HTree.hollowDeg_congr rfl (fun _ _ => rfl)
                have hcsy_hd : csy.map (HTree.hollowDeg b5) = csy.map (HTree.hollowDeg cur) :=
                  List.map_congr_left fun _ _ => HTree.hollowDeg_congr rfl (fun _ _ => rfl)
                simp only [hcx_hd, hcsy_hd]
                split_ifs <;> omega
            · simp [b5, b4, b3, b2, b1, b0, State.charge, State.setW, State.storeW]
            · intro i; rfl
            · intro a ha u hux huy
              have hneA : a ≠ "A" := by rintro rfl; simp at ha
              simp [b5, b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hux, huy, hneA]
            · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
              · intro r hr; simp [b5, b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW]; aesop
              · intro a ha i; simp [b5, b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW]; aesop
              · intro a ha u hu
                have hneA : a ≠ "A" := by rintro rfl; simp at ha
                have hne_x : u ≠ cx.root := fun h => hu (h ▸ hcx_S)
                have hne_y : u ≠ cy.root := fun h => hu (h ▸ hcy_S)
                simp [b5, b4, b3, b2, b1, b0, s4, s3, s2, s1, State.charge, State.setW, State.storeW, hne_x, hne_y, hneA]
        obtain ⟨s5, newX, hs5_run, hs5_x, hs5_rk, hs5_v, hs5_f, hs5_perm, hs5_hd, hs5_cost, hs5_A, hs5_loc, hs5_rf⟩ := hbranch
        -- Last statement of loop body: `rx := rank[x]`
        have hnewX_lt : newX.root < s5.wlen "rank" := by
          rw [hs5_rf.wlen_eq "rank", cgm.len_rank, ← cgm.w_nodeCap]
          have hmem : newX.root ∈ cx.nodes ++ cy.nodes := hs5_perm.subset newX.root_mem_nodes
          rcases List.mem_append.mp hmem with h1 | h2
          · have := cvx.mem_lt h1; rw [cgm.w_nodeCap]; omega
          · have := (cb.valid cy hcy_mem).mem_lt h2; rw [cgm.w_nodeCap]; omega
        let s6 := (s5.setW "rx" (s5.wa "rank" newX.root)).charge 1
        have hs6_run : Runs (Stmt.wset "rx" (wld "rank" (wv "x"))) s5 s6 :=
          Runs.wset (by rw [wld, wv, evalW_load (evalW_var s5 "x") (hs5_x ▸ hnewX_lt), hs5_x])
        have hbody_run : Runs _ s1 s6 :=
          Runs.seq hs2 (Runs.seq hs3 (Runs.seq hs4 (Runs.seq hs5_run hs6_run)))
        have hs6_rf_cur : RankedFrame S cur s6 :=
          hs5_rf.trans ⟨rfl, fun _ => rfl, fun _ => rfl,
            fun r hr => by simp [s6, State.charge, State.setW, show r ≠ "rx" by intro h; subst h; simp at hr],
            fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        have hs6_gm : GraphMem G s6 := hs6_rf_cur.graphMem cgm
        have hrest_in : ∀ t ∈ restA, t ∈ pre ++ cy :: post := fun t ht => by
          simp only [restA, List.mem_append, List.mem_cons] at ht ⊢; tauto
        have hrest_wa : ∀ t ∈ restA, ∀ a ∈ (["next", "child", "isRoot", "rank"] : List String),
            ∀ u ∈ t.nodes, s6.wa a u = cur.wa a u := by
          intro t ht a ha u hu
          have hne_x : u ≠ cx.root := fun h =>
            hdisj_rest u (List.mem_append_left _ (h ▸ cx.root_mem_nodes)) (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
          have hne_y : u ≠ cy.root := fun h =>
            hdisj_rest u (List.mem_append_right _ (h ▸ cy.root_mem_nodes)) (List.mem_flatMap.mpr ⟨t, ht, hu⟩)
          exact hs5_loc a ha u hne_x hne_y
        have hs6_rest_valid : ∀ t ∈ restA, HTree.Valid s6 true t := by
          intro t ht
          have ht_nd : t.nodes.Nodup :=
            (List.nodup_flatMap.mp (List.nodup_append.mp hnd_xy_rest).2.1).1 t ht
          exact (cb.valid t (hrest_in t ht)).congr ht_nd (hs6_rf_cur.w_eq "NONE" (by simp))
            (by rw [hs6_rf_cur.w_eq "nextFree" (by simp)])
            (fun u hu => hrest_wa t ht "isRoot" (by simp) u hu)
            (fun u _ => hs6_rf_cur.wa_other "item" (by simp) u)
            (fun u _ => hs6_rf_cur.va_eq "key" u)
            (fun u hu => hrest_wa t ht "rank" (by simp) u hu)
            (fun u hu => hrest_wa t ht "child" (by simp) u hu)
            (fun u hu _ => hrest_wa t ht "next" (by simp) u hu)
        have hrest_rk_eq : ∀ t ∈ restA, s6.wa "rank" t.root = cur.wa "rank" t.root :=
          fun t ht => hrest_wa t ht "rank" (by simp) t.root t.root_mem_nodes
        have hrest_rk_ne : ∀ t ∈ restA, cur.wa "rank" t.root ≠ cur.wa "rank" cx.root := by
          intro t ht heq
          have hnd_r := cb.ranks_nodup
          simp only [List.map_append, List.map_cons] at hnd_r
          rcases List.mem_append.mp ht with h1 | h2
          · exact (List.nodup_append.mp hnd_r).2.2 (cur.wa "rank" t.root) (List.mem_map_of_mem h1)
              (cur.wa "rank" cy.root) (by simp) (heq.trans hcy_rk.symm)
          · exact (List.nodup_cons.mp (List.nodup_append.mp hnd_r).2.1).1
              (hcy_rk.trans heq.symm ▸ List.mem_map_of_mem h2)
        have hs6_buckets : BucketsInv s6 restA := by
          refine ⟨hs6_rest_valid, fun t ht => ?_, (List.nodup_append.mp hnd_xy_rest).2.1,
            fun t ht => ?_, ?_, ?_⟩
          · rw [hs6_rf_cur.wa_other "item" (by simp), hs6_rf_cur.w_eq "NONE" (by simp)]
            exact cb.full t (hrest_in t ht)
          · rw [hrest_rk_eq t ht, hs6_rf_cur.w_eq "maxRankCap" (by simp)]
            exact cb.ranks_lt t (hrest_in t ht)
          · have hmap : restA.map (fun t => s6.wa "rank" t.root) = restA.map (fun t => cur.wa "rank" t.root) :=
              List.map_congr_left hrest_rk_eq
            rw [hmap]
            have hnd_r := cb.ranks_nodup
            simp only [List.map_append, List.map_cons] at hnd_r
            have hp : List.Perm (pre.map (fun t => cur.wa "rank" t.root) ++ cur.wa "rank" cy.root :: post.map (fun t => cur.wa "rank" t.root))
                (cur.wa "rank" cy.root :: (pre ++ post).map (fun t => cur.wa "rank" t.root)) := by
              rw [List.map_append]
              exact List.perm_middle
            exact (List.nodup_cons.mp (hnd_r.perm hp)).2
          · intro i hi
            rw [hs6_rf_cur.w_eq "maxRankCap" (by simp)] at hi
            by_cases hri : i = cur.wa "rank" cx.root
            · subst hri
              refine Or.inr ⟨fun t ht => by rw [hrest_rk_eq t ht]; exact hrest_rk_ne t ht, ?_⟩
              have hAi : s6.wa "A" (cur.wa "rank" cx.root) = s3.wa "A" (cur.wa "rank" cx.root) := hs5_A _
              rw [hAi, hs6_rf_cur.w_eq "NONE" (by simp)]
              simp [s3, State.charge, State.storeW]
            · rcases cb.slots i hi with ⟨t, ht, hrt, hAt⟩ | ⟨hnone, hAt⟩
              · have ht_rest : t ∈ restA := by
                  simp only [List.mem_append, List.mem_cons] at ht
                  rcases ht with h1 | rfl | h2
                  · exact List.mem_append_left _ h1
                  · exact (hri (hrt.symm.trans hcy_rk)).elim
                  · exact List.mem_append_right _ h2
                refine Or.inl ⟨t, ht_rest, (hrest_rk_eq t ht_rest).trans hrt, ?_⟩
                have hAi : s6.wa "A" i = s3.wa "A" i := hs5_A i
                rw [hAi]
                simp [s3, s2, s1, State.charge, State.storeW, State.setW, hri, hAt]
              · refine Or.inr ⟨fun t ht => by rw [hrest_rk_eq t ht]; exact hnone t (hrest_in t ht), ?_⟩
                have hAi : s6.wa "A" i = s3.wa "A" i := hs5_A i
                rw [hAi, hs6_rf_cur.w_eq "NONE" (by simp)]
                simp [s3, s2, s1, State.charge, State.storeW, State.setW, hri, hAt]
        have hs6_perm : List.Perm (newX.nodes ++ forestNodes restA) S := by
          have hp1 : List.Perm (newX.nodes ++ forestNodes restA) ((cx.nodes ++ cy.nodes) ++ forestNodes restA) :=
            List.Perm.append_right _ hs5_perm
          have hp2 : List.Perm ((cx.nodes ++ cy.nodes) ++ forestNodes restA) (cx.nodes ++ forestNodes (pre ++ cy :: post)) := by
            simpa [List.append_assoc] using List.Perm.append_left cx.nodes hperm_A.symm
          exact (hp1.trans hp2).trans cperm
        have hs6_hd : HTree.hollowDeg s6 newX + forestHollowDeg s6 restA =
            HTree.hollowDeg st tx + forestHollowDeg st A := by
          have h1 : HTree.hollowDeg s6 newX = HTree.hollowDeg s5 newX :=
            HTree.hollowDeg_congr (by simp [s6, State.charge, State.setW]) (fun _ _ => rfl)
          have h2 : forestHollowDeg s6 restA = forestHollowDeg cur restA := by
            simp only [forestHollowDeg]
            congr 1
            exact List.map_congr_left fun t _ => HTree.hollowDeg_congr
              (hs6_rf_cur.w_eq "NONE" (by simp)) (fun u _ => hs6_rf_cur.wa_other "item" (by simp) u)
          have h3 : forestHollowDeg cur (pre ++ cy :: post) = HTree.hollowDeg cur cy + forestHollowDeg cur restA := by
            simp only [forestHollowDeg, restA, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            omega
          omega
        have hrest_len : restA.length ≤ n := by
          have : (pre ++ cy :: post).length = restA.length + 1 := by simp [restA]; omega
          omega
        have hs6_v : HTree.Valid s6 true newX :=
          hs5_v.congr (hnd_xy.perm hs5_perm.symm) (by simp [s6, State.charge, State.setW])
            (by simp [s6, State.charge, State.setW])
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ _ => rfl)
        have hs6_f : s6.wa "item" newX.root ≠ s6.w "NONE" := by
          simpa [s6, State.charge, State.setW] using hs5_f
        obtain ⟨mid, res, resA, k, hrun_w, hrun_s, hbres, hk_rec, hperm_rec, hhd_rec, hcost_rec, hrf_rec⟩ :=
          ih s6 newX restA hrest_len hs6_gm
            ((hs6_rf_cur.w_eq "nextFree" (by simp)).trans cnf)
            (by simp [s6, State.charge, State.setW, hs5_x])
            (by simp [s6, State.charge, State.setW])
            hs6_v hs6_f hs6_buckets hs6_perm hs6_hd (crf.trans hs6_rf_cur)
        refine ⟨mid, res, resA, k + 1, Runs.while_step hcond (by omega) hbody_run hrun_w,
          hrun_s, hbres, ?_, hperm_rec, hhd_rec, ?_, hrf_rec⟩
        · have : (pre ++ cy :: post).length = restA.length + 1 := by simp [restA]; omega
          omega
        · have hc1' : s1.cost = cur.cost + 1 := rfl
          have hc2 : s2.cost = s1.cost + 1 := rfl
          have hc3 : s3.cost = s2.cost + 1 := rfl
          have hc4 : s4.cost = s3.cost + 1 := rfl
          have hc6 : s6.cost = s5.cost + 1 := rfl
          omega
      · -- Empty bucket `A[rx] = NONE`: exit while loop and store `A[rx] := x`!
        have hcond : evalW cur (wld "A" (wv "rx") <ʷ wv "NONE") = some 0 := by
          change evalW cur (WExpr.lt (wld "A" (wv "rx")) (WExpr.var "NONE")) = some 0
          rw [evalW_lt hA_load (evalW_var cur "NONE") hc1, hA_eq]; simp
        let cur1 := cur.charge 1
        have hw : Runs (Stmt.while (wld "A" (wv "rx") <ʷ wv "NONE") loopBody) cur cur1 := Runs.while_stop hcond
        let res := (cur1.storeW "A" (cur.wa "rank" cx.root) cx.root).charge 1
        have hstA : Runs (Stmt.wstore "A" (wv "rx") (wv "x")) cur1 res :=
          Runs.wstore (by simp [cur1, wv, State.charge, crx_eq])
            (by simp [cur1, wv, State.charge, cx_eq])
            (by show cur.wa "rank" cx.root < cur.wlen "A"; rw [cgm.len_A, ← cgm.w_maxRankCap]; exact hrx_lt)
        refine ⟨cur1, res, cx :: curA, 0, hw, hstA, ?_, by simp, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, cnd_all, ?_, ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact cvx.congr cnd_x rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
            · exact (cb.valid t ht').congr ((List.nodup_flatMap.mp (List.nodup_append.mp cnd_all).2.1).1 t ht')
                rfl le_rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact cfx
            · exact cb.full t ht'
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hrx_lt
            · exact cb.ranks_lt t ht'
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, cb.ranks_nodup⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨t, ht, hrt⟩ := hmem
            exact hno_rk t ht hrt
          · intro i hi
            by_cases hri : cur.wa "rank" cx.root = i
            · exact Or.inl ⟨cx, by simp, hri, by simp [res, cur1, State.charge, State.storeW, hri]⟩
            · rcases cb.slots i hi with ⟨t, ht, hrt, hAt⟩ | ⟨hnone, hAt⟩
              · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, hrt,
                  by simp [res, cur1, State.charge, State.storeW, Ne.symm hri, hAt]⟩
              · refine Or.inr ⟨?_, by simp [res, cur1, State.charge, State.storeW, Ne.symm hri, hAt]⟩
                intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact hri
                · exact hnone t ht'
        · simpa [forestNodes] using cperm
        · have h1 : HTree.hollowDeg res cx = HTree.hollowDeg cur cx :=
            HTree.hollowDeg_congr rfl (fun _ _ => by simp [res, cur1, State.charge, State.storeW])
          have h2 : curA.map (HTree.hollowDeg res) = curA.map (HTree.hollowDeg cur) :=
            List.map_congr_left fun _ _ => HTree.hollowDeg_congr rfl (fun _ _ => by simp [res, cur1, State.charge, State.storeW])
          simp only [forestHollowDeg, List.map_cons, List.sum_cons, h1, h2]
          simpa [forestHollowDeg] using chdeg
        · have hc : res.cost = cur.cost + 2 := rfl
          omega
        · refine crf.trans ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
            fun _ _ => rfl, ?_, ?_⟩
          · intro a ha i; simp [res, cur1, State.charge, State.storeW, show a ≠ "A" by intro h; subst h; simp at ha]
          · intro a ha u _; simp [res, cur1, State.charge, State.storeW, show a ≠ "A" by intro h; subst h; simp at ha]
  have hst0_rf : RankedFrame S st st0 :=
    ⟨rfl, fun _ => rfl, fun _ => rfl,
     fun r hr => by simp [st0, State.charge, State.setW, show r ≠ "rx" by intro h; subst h; simp at hr],
     fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hst0_v : HTree.Valid st0 true tx :=
    hvx.congr (List.nodup_append.mp hnd).1 (by simp [st0, State.charge, State.setW])
      (by simp [st0, State.charge, State.setW])
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hst0_f : st0.wa "item" tx.root ≠ st0.w "NONE" := by
    simpa [st0, State.charge, State.setW] using hfx
  have hst0_b : BucketsInv st0 A := by
    refine ⟨fun t ht => (hb.valid t ht).congr ((List.nodup_flatMap.mp hb.nodup).1 t ht)
        (by simp [st0, State.charge, State.setW]) (by simp [st0, State.charge, State.setW])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl),
      fun t ht => by simpa [st0, State.charge, State.setW] using hb.full t ht,
      hb.nodup,
      fun t ht => by simpa [st0, State.charge, State.setW] using hb.ranks_lt t ht,
      hb.ranks_nodup,
      fun i hi => by simpa [st0, State.charge, State.setW] using hb.slots i (by simpa [st0, State.charge, State.setW] using hi)⟩
  have hst0_hd : HTree.hollowDeg st0 tx + forestHollowDeg st0 A =
      HTree.hollowDeg st tx + forestHollowDeg st A := by
    have h1 : HTree.hollowDeg st0 tx = HTree.hollowDeg st tx :=
      HTree.hollowDeg_congr (by simp [st0, State.charge, State.setW]) (fun _ _ => rfl)
    have h2 : forestHollowDeg st0 A = forestHollowDeg st A := by
      simp only [forestHollowDeg]
      congr 1
      exact List.map_congr_left fun _ _ => HTree.hollowDeg_congr (by simp [st0, State.charge, State.setW]) (fun _ _ => rfl)
    omega
  obtain ⟨mid, res, resA, k, hrun_w, hrun_s, hbres, hk, hperm, hhd, hcost, hrf⟩ :=
    hloop A.length st0 tx A le_rfl (hst0_rf.graphMem gm) (by simp [st0, State.charge, State.setW])
      (by simp [st0, State.charge, State.setW, hx])
      (by simp [st0, State.charge, State.setW])
      hst0_v hst0_f hst0_b (List.Perm.refl S) hst0_hd hst0_rf
  refine ⟨res, resA, k, Runs.seq hstep0 (Runs.seq hrun_w hrun_s), hbres, hk, hperm, hhd, ?_, hrf⟩
  have hc0 : st0.cost = st.cost + 1 := rfl
  omega

end HollowSSSP
