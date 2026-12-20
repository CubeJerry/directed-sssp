import Submission.HeapState

/-!
Big-step verification of `Code.stmtBuildAdj` and the initialization prefix of `Code.stmtSetup`
(up to the source-insertion call `Code.stmtInsert`).
-/

namespace HollowSSSP

open Frontier Frontier.RAM Code
open scoped ENNReal NNReal

/-! ### Non-unfolding projection lemmas for `Frontier.RAM.State` updates -/

private theorem charge_w (s : Memory) (k : ℕ) (x : String) : (s.charge k).w x = s.w x := rfl
private theorem charge_v (s : Memory) (k : ℕ) (x : String) : (s.charge k).v x = s.v x := rfl
private theorem charge_wa (s : Memory) (k : ℕ) (a : String) (i : ℕ) : (s.charge k).wa a i = s.wa a i := rfl
private theorem charge_va (s : Memory) (k : ℕ) (a : String) (i : ℕ) : (s.charge k).va a i = s.va a i := rfl
private theorem charge_wlen (s : Memory) (k : ℕ) (a : String) : (s.charge k).wlen a = s.wlen a := rfl
private theorem charge_vlen (s : Memory) (k : ℕ) (a : String) : (s.charge k).vlen a = s.vlen a := rfl
private theorem charge_cap (s : Memory) (k : ℕ) : (s.charge k).cap = s.cap := rfl
private theorem charge_cost (s : Memory) (k : ℕ) : (s.charge k).cost = s.cost + k := rfl

private theorem setW_w (s : Memory) (x : String) (v : ℕ) (y : String) :
    (s.setW x v).w y = if y = x then v else s.w y := rfl
private theorem setW_v (s : Memory) (x : String) (v : ℕ) (y : String) : (s.setW x v).v y = s.v y := rfl
private theorem setW_wa (s : Memory) (x : String) (v : ℕ) (a : String) (i : ℕ) : (s.setW x v).wa a i = s.wa a i := rfl
private theorem setW_va (s : Memory) (x : String) (v : ℕ) (a : String) (i : ℕ) : (s.setW x v).va a i = s.va a i := rfl
private theorem setW_wlen (s : Memory) (x : String) (v : ℕ) (a : String) : (s.setW x v).wlen a = s.wlen a := rfl
private theorem setW_vlen (s : Memory) (x : String) (v : ℕ) (a : String) : (s.setW x v).vlen a = s.vlen a := rfl
private theorem setW_cap (s : Memory) (x : String) (v : ℕ) : (s.setW x v).cap = s.cap := rfl
private theorem setW_cost (s : Memory) (x : String) (v : ℕ) : (s.setW x v).cost = s.cost := rfl

private theorem setV_w (s : Memory) (x : String) (v : ℝ≥0) (y : String) : (s.setV x v).w y = s.w y := rfl
private theorem setV_v (s : Memory) (x : String) (v : ℝ≥0) (y : String) :
    (s.setV x v).v y = if y = x then v else s.v y := rfl
private theorem setV_wa (s : Memory) (x : String) (v : ℝ≥0) (a : String) (i : ℕ) : (s.setV x v).wa a i = s.wa a i := rfl
private theorem setV_va (s : Memory) (x : String) (v : ℝ≥0) (a : String) (i : ℕ) : (s.setV x v).va a i = s.va a i := rfl
private theorem setV_wlen (s : Memory) (x : String) (v : ℝ≥0) (a : String) : (s.setV x v).wlen a = s.wlen a := rfl
private theorem setV_vlen (s : Memory) (x : String) (v : ℝ≥0) (a : String) : (s.setV x v).vlen a = s.vlen a := rfl
private theorem setV_cap (s : Memory) (x : String) (v : ℝ≥0) : (s.setV x v).cap = s.cap := rfl
private theorem setV_cost (s : Memory) (x : String) (v : ℝ≥0) : (s.setV x v).cost = s.cost := rfl

private theorem storeW_w (s : Memory) (arr : String) (i v : ℕ) (y : String) : (s.storeW arr i v).w y = s.w y := rfl
private theorem storeW_v (s : Memory) (arr : String) (i v : ℕ) (y : String) : (s.storeW arr i v).v y = s.v y := rfl
private theorem storeW_wa (s : Memory) (arr : String) (i v : ℕ) (a : String) (j : ℕ) :
    (s.storeW arr i v).wa a j = if a = arr ∧ j = i then v else s.wa a j := rfl
private theorem storeW_va (s : Memory) (arr : String) (i v : ℕ) (a : String) (j : ℕ) :
    (s.storeW arr i v).va a j = s.va a j := rfl
private theorem storeW_wlen (s : Memory) (arr : String) (i v : ℕ) (a : String) :
    (s.storeW arr i v).wlen a = s.wlen a := rfl
private theorem storeW_vlen (s : Memory) (arr : String) (i v : ℕ) (a : String) :
    (s.storeW arr i v).vlen a = s.vlen a := rfl
private theorem storeW_cap (s : Memory) (arr : String) (i v : ℕ) : (s.storeW arr i v).cap = s.cap := rfl
private theorem storeW_cost (s : Memory) (arr : String) (i v : ℕ) : (s.storeW arr i v).cost = s.cost := rfl

private theorem storeV_w (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (y : String) :
    (s.storeV arr i v).w y = s.w y := rfl
private theorem storeV_v (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (y : String) :
    (s.storeV arr i v).v y = s.v y := rfl
private theorem storeV_wa (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (a : String) (j : ℕ) :
    (s.storeV arr i v).wa a j = s.wa a j := rfl
private theorem storeV_va (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (a : String) (j : ℕ) :
    (s.storeV arr i v).va a j = if a = arr ∧ j = i then v else s.va a j := rfl
private theorem storeV_wlen (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (a : String) :
    (s.storeV arr i v).wlen a = s.wlen a := rfl
private theorem storeV_vlen (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) (a : String) :
    (s.storeV arr i v).vlen a = s.vlen a := rfl
private theorem storeV_cap (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) : (s.storeV arr i v).cap = s.cap := rfl
private theorem storeV_cost (s : Memory) (arr : String) (i : ℕ) (v : ℝ≥0) : (s.storeV arr i v).cost = s.cost := rfl

private theorem allocW_w (s : Memory) (arr : String) (k : ℕ) (y : String) : (s.allocW arr k).w y = s.w y := rfl
private theorem allocW_v (s : Memory) (arr : String) (k : ℕ) (y : String) : (s.allocW arr k).v y = s.v y := rfl
private theorem allocW_wa (s : Memory) (arr : String) (k : ℕ) (a : String) (j : ℕ) :
    (s.allocW arr k).wa a j = if a = arr then 0 else s.wa a j := rfl
private theorem allocW_va (s : Memory) (arr : String) (k : ℕ) (a : String) (j : ℕ) :
    (s.allocW arr k).va a j = s.va a j := rfl
private theorem allocW_wlen (s : Memory) (arr : String) (k : ℕ) (a : String) :
    (s.allocW arr k).wlen a = if a = arr then k else s.wlen a := rfl
private theorem allocW_vlen (s : Memory) (arr : String) (k : ℕ) (a : String) :
    (s.allocW arr k).vlen a = s.vlen a := rfl
private theorem allocW_cap (s : Memory) (arr : String) (k : ℕ) : (s.allocW arr k).cap = s.cap := rfl
private theorem allocW_cost (s : Memory) (arr : String) (k : ℕ) : (s.allocW arr k).cost = s.cost := rfl

private theorem allocV_w (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (y : String) :
    (s.allocV arr k z).w y = s.w y := rfl
private theorem allocV_v (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (y : String) :
    (s.allocV arr k z).v y = s.v y := rfl
private theorem allocV_wa (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (a : String) (j : ℕ) :
    (s.allocV arr k z).wa a j = s.wa a j := rfl
private theorem allocV_va (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (a : String) (j : ℕ) :
    (s.allocV arr k z).va a j = if a = arr then z else s.va a j := rfl
private theorem allocV_wlen (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (a : String) :
    (s.allocV arr k z).wlen a = s.wlen a := rfl
private theorem allocV_vlen (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) (a : String) :
    (s.allocV arr k z).vlen a = if a = arr then k else s.vlen a := rfl
private theorem allocV_cap (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) : (s.allocV arr k z).cap = s.cap := rfl
private theorem allocV_cost (s : Memory) (arr : String) (k : ℕ) (z : ℝ≥0) : (s.allocV arr k z).cost = s.cost := rfl

/-! ### `Runs` sequencing helpers and word-capacity bounds -/

theorem Runs.seq_inv {a b : Stmt} {s t : Memory} (h : Runs (.seq a b) s t) :
    ∃ r, Runs a s r ∧ Runs b r t := by
  obtain ⟨f, hf⟩ := h
  cases f with
  | zero => simp [exec] at hf
  | succ f =>
    rw [exec_seq, Option.bind_eq_some_iff] at hf
    obtain ⟨r, h1, h2⟩ := hf
    exact ⟨r, ⟨f, h1⟩, ⟨f, h2⟩⟩

theorem Runs.seqList_append {xs ys : List Stmt} {s r t : Memory}
    (hx : xs ≠ []) (hy : ys ≠ [])
    (h1 : Runs (seqList xs) s r) (h2 : Runs (seqList ys) r t) :
    Runs (seqList (xs ++ ys)) s t := by
  match xs with
  | [] => exact (hx rfl).elim
  | [x] =>
    match ys with
    | [] => exact (hy rfl).elim
    | y :: ys' => exact Runs.seq h1 h2
  | x :: x' :: xs' =>
    obtain ⟨m, hm1, hm2⟩ := Runs.seq_inv h1
    have ih := Runs.seqList_append (xs := x' :: xs') (ys := ys) (by simp) hy hm2 h2
    exact Runs.seq hm1 ih

/-- Capacity inequalities for `cap = (G.n + G.m + 2) ^ 3` when `0 < G.n`. -/
theorem init_cap_bounds {G : Graph} (hn : 0 < G.n) :
    4 < (G.n + G.m + 2) ^ 3 ∧
    G.n + G.m + 1 < (G.n + G.m + 2) ^ 3 ∧
    2 * Nat.log 2 (G.n + G.m + 1) + 4 < (G.n + G.m + 2) ^ 3 := by
  have hk : 1 ≤ G.n + G.m := by omega
  have hlog : Nat.log 2 (G.n + G.m + 1) ≤ G.n + G.m + 1 := GraphMem.log_le _
  have hpow : (G.n + G.m + 2) ^ 3 = (G.n + G.m + 2) * (G.n + G.m + 2) * (G.n + G.m + 2) := by
    ring
  rw [hpow]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Reusable array-fill loop `i := 0; while (i < bound) { arr[i] := val; i := i + 1 }` -/

private def fillLoopStmts (arr boundVar valVar : String) : List Stmt := [
  Stmt.wset "i" (wl 0),
  Stmt.while (wv "i" <ʷ wv boundVar) (seqList [
    Stmt.wstore arr (wv "i") (wv valVar),
    Stmt.wset "i" (wv "i" +ʷ wl 1)
  ])
]

private theorem run_fill_loop {st : Memory} {arr boundVar valVar : String}
    (hbne : boundVar ≠ "i") (hvne : valVar ≠ "i")
    (hc1 : 1 < st.cap) (hblt : st.w boundVar < st.cap) (hblen : st.w boundVar ≤ st.wlen arr) :
    ∃ st' : Memory,
      Runs (seqList (fillLoopStmts arr boundVar valVar)) st st' ∧
      st'.cap = st.cap ∧
      st'.cost = st.cost + 3 * st.w boundVar + 2 ∧
      (∀ a, st'.wlen a = st.wlen a) ∧
      (∀ a, st'.vlen a = st.vlen a) ∧
      (∀ r, r ≠ "i" → st'.w r = st.w r) ∧
      (∀ r, st'.v r = st.v r) ∧
      (∀ a j, st'.va a j = st.va a j) ∧
      (∀ j < st.w boundVar, st'.wa arr j = st.w valVar) ∧
      (∀ a j, a ≠ arr → st'.wa a j = st.wa a j) := by
  let B := st.w boundVar
  let V := st.w valVar
  let s0 := (st.setW "i" 0).charge 1
  have hstep0 : Runs (Stmt.wset "i" (wl 0)) st s0 :=
    Runs.wset (evalW_lit (by omega))
  let Inv : ℕ → Memory → Prop := fun rem cur =>
    rem ≤ B ∧
    cur.w "i" = B - rem ∧
    cur.cap = st.cap ∧
    cur.cost = st.cost + 1 + 3 * (B - rem) ∧
    (∀ a, cur.wlen a = st.wlen a) ∧
    (∀ a, cur.vlen a = st.vlen a) ∧
    (∀ r, r ≠ "i" → cur.w r = st.w r) ∧
    (∀ r, cur.v r = st.v r) ∧
    (∀ a j, cur.va a j = st.va a j) ∧
    (∀ j < B - rem, cur.wa arr j = V) ∧
    (∀ a j, a ≠ arr → cur.wa a j = st.wa a j)
  have hInv0 : Inv B s0 := by
    refine ⟨le_rfl, by simp [s0, charge_w, setW_w], rfl,
      by simp [s0, charge_cost, setW_cost],
      fun _ => rfl, fun _ => rfl,
      fun r hr => by simp [s0, charge_w, setW_w, hr],
      fun _ => rfl, fun _ _ => rfl,
      fun j hj => by omega,
      fun _ _ _ => rfl⟩
  have hexit : ∀ cur, Inv 0 cur → evalW cur (wv "i" <ʷ wv boundVar) = some 0 := by
    intro cur hI
    rcases hI with ⟨_, hi, hcap, _, _, _, hw, _, _, _, _⟩
    have hB : cur.w boundVar = B := hw boundVar hbne
    have hlt := evalW_lt (s := cur) (evalW_var cur "i") (evalW_var cur boundVar) (by omega)
    rw [hi, hB] at hlt
    simpa [wv] using hlt
  have hstep : ∀ k cur, Inv (k + 1) cur →
      ∃ q r, evalW cur (wv "i" <ʷ wv boundVar) = some q ∧ q ≠ 0 ∧
        Runs (seqList [Stmt.wstore arr (wv "i") (wv valVar), Stmt.wset "i" (wv "i" +ʷ wl 1)])
          (cur.charge 1) r ∧ Inv k r := by
    intro k cur hI
    rcases hI with ⟨hkB, hi, hcap, hcost, hwlen, hvlen, hw, hv, hva, hfill, hother⟩
    have hB : cur.w boundVar = B := hw boundVar hbne
    have hV : cur.w valVar = V := hw valVar hvne
    have hlt_val : B - (k + 1) < B := by omega
    have hcond : evalW cur (wv "i" <ʷ wv boundVar) = some 1 := by
      have h := evalW_lt (s := cur) (evalW_var cur "i") (evalW_var cur boundVar) (by omega)
      rw [hi, hB] at h
      simpa [wv, hlt_val] using h
    let c1 := cur.charge 1
    let c2 := (c1.storeW arr (B - (k + 1)) V).charge 1
    let c3 := (c2.setW "i" (B - (k + 1) + 1)).charge 1
    have hst1 : Runs (Stmt.wstore arr (wv "i") (wv valVar)) c1 c2 :=
      Runs.wstore (by simp [c1, wv, charge_w, hi]) (by simp [c1, wv, charge_w, hV])
        (by show B - (k + 1) < cur.wlen arr; rw [hwlen arr]; omega)
    have hst2 : Runs (Stmt.wset "i" (wv "i" +ʷ wl 1)) c2 c3 := by
      refine Runs.wset ?_
      change evalW c2 (WExpr.add (WExpr.var "i") (WExpr.lit 1)) = some (B - (k + 1) + 1)
      have hc2_cap : c2.cap = st.cap := hcap
      exact evalW_add (by simp [c2, c1, charge_w, storeW_w, hi])
        (evalW_lit (by omega)) (by omega)
    refine ⟨1, c3, hcond, by omega, Runs.seq hst1 hst2, ?_⟩
    have hsub : B - k = B - (k + 1) + 1 := by omega
    refine ⟨by omega, by simp [c3, charge_w, setW_w, hsub],
      by simp [c3, c2, c1, charge_cap, setW_cap, storeW_cap, hcap],
      by simp [c3, c2, c1, charge_cost, setW_cost, storeW_cost, hcost]; omega,
      fun a => by simp [c3, c2, c1, charge_wlen, setW_wlen, storeW_wlen, hwlen a],
      fun a => by simp [c3, c2, c1, charge_vlen, setW_vlen, storeW_vlen, hvlen a],
      fun r hr => by simp [c3, c2, c1, charge_w, setW_w, storeW_w, hr, hw r hr],
      fun r => by simp [c3, c2, c1, charge_v, setW_v, storeW_v, hv r],
      fun a j => by simp [c3, c2, c1, charge_va, setW_va, storeW_va, hva a j],
      ?_,
      fun a j ha => by simp [c3, c2, c1, charge_wa, setW_wa, storeW_wa, ha, hother a j ha]⟩
    intro j hj
    by_cases hjeq : j = B - (k + 1)
    · subst hjeq; simp [c3, c2, c1, charge_wa, setW_wa, storeW_wa]
    · simp only [c3, c2, c1, charge_wa, setW_wa, storeW_wa, hjeq, and_false, ↓reduceIte]
      exact hfill j (by omega)
  obtain ⟨r, hloop, hInvEnd⟩ := Runs.while_counted hexit hstep hInv0
  rcases hInvEnd with ⟨_, _, hcap, hcost, hwlen, hvlen, hw, hv, hva, hfill, hother⟩
  refine ⟨r.charge 1, Runs.seq hstep0 hloop,
    hcap, by simp [charge_cost, hcost]; omega,
    hwlen, hvlen, hw, hv, hva,
    fun j hj => hfill j (by omega), hother⟩

/-! ### Prefix outgoing edge lists and `Code.stmtBuildAdj` -/

/-- Outgoing edges of `u` among edge indices `0, 1, ..., k - 1`, in descending index order. -/
def outEdgesPrefix (G : Graph) (u : Fin G.n) (k : ℕ) : List (Fin G.m) :=
  ((List.finRange G.m).take k).reverse.filter (fun e => G.src e == u)

theorem outEdgesPrefix_zero (G : Graph) (u : Fin G.n) :
    outEdgesPrefix G u 0 = [] := by
  simp [outEdgesPrefix]

theorem outEdgesPrefix_full (G : Graph) (u : Fin G.n) :
    outEdgesPrefix G u G.m = outEdges G u := by
  simp only [outEdgesPrefix, outEdges]
  rw [List.take_of_length_le (by simp)]

theorem outEdgesPrefix_lt {G : Graph} {u : Fin G.n} {k : ℕ} {e : Fin G.m}
    (he : e ∈ outEdgesPrefix G u k) : e.val < k := by
  simp only [outEdgesPrefix, List.mem_filter, List.mem_reverse] at he
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he.1
  have hlen : ((List.finRange G.m).take k).length = min k G.m := by simp
  have hik : i < k := by omega
  have him : i < G.m := by omega
  rw [List.getElem_take, List.getElem_finRange] at hget
  have hval : e.val = i := congrArg Fin.val hget.symm
  omega

theorem outEdgesPrefix_succ {G : Graph} {u : Fin G.n} {k : ℕ} (hk : k < G.m) :
    outEdgesPrefix G u (k + 1) =
      if G.src ⟨k, hk⟩ = u then ⟨k, hk⟩ :: outEdgesPrefix G u k else outEdgesPrefix G u k := by
  have hlen : k < (List.finRange G.m).length := by simpa using hk
  have htake : (List.finRange G.m).take (k + 1) = (List.finRange G.m).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem hlen]
    simp
  simp only [outEdgesPrefix, htake, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.filter_cons]
  by_cases h : G.src ⟨k, hk⟩ = u <;> simp [h]

theorem AdjListRep.congr_enext {st st' : Memory} {G : Graph} {ptr : ℕ} {es : List (Fin G.m)}
    (hen : ∀ e ∈ es, st'.wa "enext" e.val = st.wa "enext" e.val)
    (hrep : AdjListRep st G ptr es) : AdjListRep st' G ptr es := by
  induction es generalizing ptr with
  | nil => exact hrep
  | cons e rest ih =>
    rcases hrep with ⟨rfl, hrest⟩
    refine ⟨rfl, ?_⟩
    rw [hen e (by simp)]
    exact ih (fun e' he' => hen e' (List.mem_cons_of_mem _ he')) hrest

/-- Exact execution lemma for `Code.stmtBuildAdj` with exact cost `4 * G.n + 6 * G.m + 6`. -/
theorem run_buildAdj_exact (G : Graph) (s : Fin G.n) :
    ∃ st1 : Memory,
      Runs Code.stmtBuildAdj (initState hollowDijkstraProgram G s) st1 ∧
      st1.cap = (G.n + G.m + 2) ^ 3 ∧
      st1.w "n" = G.n ∧
      st1.w "m" = G.m ∧
      st1.w "s" = s.val ∧
      st1.wlen "src" = G.m ∧
      st1.wlen "dst" = G.m ∧
      st1.vlen "w" = G.m ∧
      st1.wlen "head" = G.n ∧
      st1.wlen "enext" = G.m ∧
      (∀ e : Fin G.m, st1.wa "src" e.val = (G.src e).val) ∧
      (∀ e : Fin G.m, st1.wa "dst" e.val = (G.dst e).val) ∧
      (∀ e : Fin G.m, st1.va "w" e.val = G.w e) ∧
      (∀ u : Fin G.n, AdjListRep st1 G (st1.wa "head" u.val) (outEdges G u)) ∧
      st1.cost = 4 * G.n + 6 * G.m + 6 := by
  have hn : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  obtain ⟨hc4, hnm_cap, _⟩ := init_cap_bounds hn
  let s0 := initState hollowDijkstraProgram G s
  -- Step 1: walloc "head" n; walloc "enext" m
  let sa := (s0.allocW "head" G.n).charge (G.n + 1)
  have hra : Runs (Stmt.walloc "head" (wv "n")) s0 sa :=
    Runs.walloc (by simp [s0, wv, initState])
  let sb := (sa.allocW "enext" G.m).charge (G.m + 1)
  have hrb : Runs (Stmt.walloc "enext" (wv "m")) sa sb :=
    Runs.walloc (by simp [sa, s0, wv, initState, allocW_w, charge_w])
  have hsb_cap : sb.cap = (G.n + G.m + 2) ^ 3 := rfl
  have hsb_n : sb.w "n" = G.n := by simp [sb, sa, s0, initState, allocW_w, charge_w]
  have hsb_m : sb.w "m" = G.m := by simp [sb, sa, s0, initState, allocW_w, charge_w]
  have hsb_s : sb.w "s" = s.val := by simp [sb, sa, s0, initState, allocW_w, charge_w]
  have hsb_lhead : sb.wlen "head" = G.n := by simp [sb, sa, allocW_wlen, charge_wlen]
  -- Step 2: fill head[0..n-1] := m
  obtain ⟨sc, hrc, hsc_cap, hsc_cost, hsc_wlen, hsc_vlen, hsc_w, _, hsc_va, hsc_head, hsc_wa_other⟩ :=
    run_fill_loop (st := sb) (arr := "head") (boundVar := "n") (valVar := "m")
      (by decide) (by decide)
      (by rw [hsb_cap]; omega)
      (by rw [hsb_n, hsb_cap]; omega)
      (by rw [hsb_n, hsb_lhead])
  have hsc_n : sc.w "n" = G.n := (hsc_w "n" (by decide)).trans hsb_n
  have hsc_m : sc.w "m" = G.m := (hsc_w "m" (by decide)).trans hsb_m
  have hsc_s : sc.w "s" = s.val := (hsc_w "s" (by decide)).trans hsb_s
  have hsc_cap_eq : sc.cap = (G.n + G.m + 2) ^ 3 := hsc_cap.trans hsb_cap
  have hsc_cost_eq : sc.cost = 4 * G.n + G.m + 4 := by
    rw [hsc_cost, hsb_n]
    have hsb_cost : sb.cost = 0 + (G.n + 1) + (G.m + 1) := rfl
    omega
  -- Step 3: wset "e" 0
  let sd := (sc.setW "e" 0).charge 1
  have hrd : Runs (Stmt.wset "e" (wl 0)) sc sd :=
    Runs.wset (evalW_lit (by omega))
  -- Step 4: edge insertion loop
  let edgeBody : Stmt := seqList [
    Stmt.wset "u_e" (wld "src" (wv "e")),
    Stmt.wstore "enext" (wv "e") (wld "head" (wv "u_e")),
    Stmt.wstore "head" (wv "u_e") (wv "e"),
    Stmt.wset "e" (wv "e" +ʷ wl 1)
  ]
  let Inv : ℕ → Memory → Prop := fun rem cur =>
    rem ≤ G.m ∧
    cur.w "e" = G.m - rem ∧
    cur.cap = (G.n + G.m + 2) ^ 3 ∧
    cur.cost = 4 * G.n + G.m + 5 + 5 * (G.m - rem) ∧
    (∀ a, cur.wlen a = sc.wlen a) ∧
    (∀ a, cur.vlen a = sc.vlen a) ∧
    (∀ r, r ≠ "e" → r ≠ "u_e" → cur.w r = sc.w r) ∧
    (∀ a j, cur.va a j = sc.va a j) ∧
    (∀ a j, a ≠ "head" → a ≠ "enext" → cur.wa a j = sc.wa a j) ∧
    (∀ u : Fin G.n, AdjListRep cur G (cur.wa "head" u.val) (outEdgesPrefix G u (G.m - rem)))
  have hInv0 : Inv G.m sd := by
    refine ⟨le_rfl, by simp [sd, charge_w, setW_w],
      by simp [sd, charge_cap, setW_cap, hsc_cap_eq],
      by simp [sd, charge_cost, setW_cost, hsc_cost_eq],
      fun _ => rfl, fun _ => rfl,
      fun r hre _ => by simp [sd, charge_w, setW_w, hre],
      fun _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    intro u
    rw [Nat.sub_self, outEdgesPrefix_zero]
    show sc.wa "head" u.val = G.m
    exact (hsc_head u.val (by rw [hsb_n]; exact u.isLt)).trans hsb_m
  have hexit : ∀ cur, Inv 0 cur → evalW cur (wv "e" <ʷ wv "m") = some 0 := by
    intro cur hI
    rcases hI with ⟨_, he, hcap, _, _, _, hw, _, _, _⟩
    have hm : cur.w "m" = G.m := (hw "m" (by decide) (by decide)).trans hsc_m
    have hlt := evalW_lt (s := cur) (evalW_var cur "e") (evalW_var cur "m") (by omega)
    rw [he, hm] at hlt
    simpa [wv] using hlt
  have hstep : ∀ rem cur, Inv (rem + 1) cur →
      ∃ q r, evalW cur (wv "e" <ʷ wv "m") = some q ∧ q ≠ 0 ∧
        Runs edgeBody (cur.charge 1) r ∧ Inv rem r := by
    intro rem cur hI
    rcases hI with ⟨hrem, he, hcap, hcost, hwlen, hvlen, hw, hva, hwa_other, hadj⟩
    set k := G.m - (rem + 1) with hk_def
    have hkm : k < G.m := by omega
    have hm : cur.w "m" = G.m := (hw "m" (by decide) (by decide)).trans hsc_m
    have hcond : evalW cur (wv "e" <ʷ wv "m") = some 1 := by
      have h := evalW_lt (s := cur) (evalW_var cur "e") (evalW_var cur "m") (by omega)
      rw [he, hm] at h
      simpa [wv, hkm] using h
    have hlen_src : cur.wlen "src" = G.m := by
      rw [hwlen "src", hsc_wlen "src"]; simp [sb, sa, s0, initState, allocW_wlen, charge_wlen]
    have hlen_head : cur.wlen "head" = G.n := by
      rw [hwlen "head", hsc_wlen "head", hsb_lhead]
    have hlen_enext : cur.wlen "enext" = G.m := by
      rw [hwlen "enext", hsc_wlen "enext"]; simp [sb, sa, allocW_wlen, charge_wlen]
    have hsrc_k : cur.wa "src" k = (G.src ⟨k, hkm⟩).val := by
      rw [hwa_other "src" k (by decide) (by decide), hsc_wa_other "src" k (by decide)]
      simp [sb, sa, s0, initState, allocW_wa, charge_wa, hkm]
    let u0 : Fin G.n := G.src ⟨k, hkm⟩
    let c1 := cur.charge 1
    let c2 := (c1.setW "u_e" u0.val).charge 1
    let c3 := (c2.storeW "enext" k (cur.wa "head" u0.val)).charge 1
    let c4 := (c3.storeW "head" u0.val k).charge 1
    let c5 := (c4.setW "e" (k + 1)).charge 1
    have h1 : Runs (Stmt.wset "u_e" (wld "src" (wv "e"))) c1 c2 := by
      refine Runs.wset ?_
      have hld := evalW_load (s := c1) (arr := "src") (e := wv "e") (i := k)
        (by simp [c1, wv, charge_w, he]) (by simp [c1, charge_wlen, hlen_src, hkm])
      simpa [c1, wld, charge_wa, hsrc_k] using hld
    have h2 : Runs (Stmt.wstore "enext" (wv "e") (wld "head" (wv "u_e"))) c2 c3 := by
      refine Runs.wstore (by simp [c2, c1, wv, charge_w, setW_w, he]) ?_
        (by simp [c2, c1, charge_wlen, setW_wlen, hlen_enext, hkm])
      have hld := evalW_load (s := c2) (arr := "head") (e := wv "u_e") (i := u0.val)
        (by simp [c2, wv, charge_w, setW_w])
        (by simp [c2, c1, charge_wlen, setW_wlen, hlen_head, u0.isLt])
      simpa [c2, c1, wld, charge_wa, setW_wa] using hld
    have h3 : Runs (Stmt.wstore "head" (wv "u_e") (wv "e")) c3 c4 :=
      Runs.wstore (by simp [c3, c2, wv, charge_w, storeW_w, setW_w])
        (by simp [c3, c2, c1, wv, charge_w, storeW_w, setW_w, he])
        (by simp [c3, c2, c1, charge_wlen, storeW_wlen, setW_wlen, hlen_head, u0.isLt])
    have h4 : Runs (Stmt.wset "e" (wv "e" +ʷ wl 1)) c4 c5 := by
      refine Runs.wset ?_
      change evalW c4 (WExpr.add (WExpr.var "e") (WExpr.lit 1)) = some (k + 1)
      have hc4_cap : c4.cap = (G.n + G.m + 2) ^ 3 := hcap
      exact evalW_add (by simp [c4, c3, c2, c1, charge_w, storeW_w, setW_w, he])
        (evalW_lit (by omega)) (by omega)
    have hsub : G.m - rem = k + 1 := by omega
    refine ⟨1, c5, hcond, by omega, Runs.seq h1 (Runs.seq h2 (Runs.seq h3 h4)), ?_⟩
    refine ⟨by omega, by simp [c5, charge_w, setW_w, hsub],
      by simp [c5, c4, c3, c2, c1, charge_cap, storeW_cap, setW_cap, hcap],
      by simp [c5, c4, c3, c2, c1, charge_cost, storeW_cost, setW_cost, hcost]; omega,
      fun a => by simp [c5, c4, c3, c2, c1, charge_wlen, storeW_wlen, setW_wlen, hwlen a],
      fun a => by simp [c5, c4, c3, c2, c1, charge_vlen, storeW_vlen, setW_vlen, hvlen a],
      fun r hre hru => by
        simp [c5, c4, c3, c2, c1, charge_w, storeW_w, setW_w, hre, hru, hw r hre hru],
      fun a j => by simp [c5, c4, c3, c2, c1, charge_va, storeW_va, setW_va, hva a j],
      fun a j hah hae => by
        simp [c5, c4, c3, c2, c1, charge_wa, storeW_wa, setW_wa, hah, hae,
          hwa_other a j hah hae],
      ?_⟩
    intro u
    rw [hsub, outEdgesPrefix_succ hkm]
    have hen_frame : ∀ e ∈ outEdgesPrefix G u k, c5.wa "enext" e.val = cur.wa "enext" e.val := by
      intro e he'
      have hlt_e : e.val < k := outEdgesPrefix_lt he'
      have hne_e : e.val ≠ k := by omega
      simp [c5, c4, c3, c2, c1, charge_wa, storeW_wa, setW_wa, hne_e]
    have hrep_prev : AdjListRep c5 G (cur.wa "head" u.val) (outEdgesPrefix G u k) :=
      (hadj u).congr_enext hen_frame
    by_cases hu : G.src ⟨k, hkm⟩ = u
    · simp only [hu, ↓reduceIte]
      have huval : u.val = u0.val := by rw [← hu]
      refine ⟨?_, ?_⟩
      · simp [c5, c4, charge_wa, storeW_wa, setW_wa, huval]
      · have hen_k : c5.wa "enext" k = cur.wa "head" u.val := by
          simp [c5, c4, c3, c2, c1, charge_wa, storeW_wa, setW_wa, huval]
        rw [hen_k]
        exact hrep_prev
    · simp only [hu, ↓reduceIte]
      have huval : u.val ≠ u0.val := fun h => hu (Fin.ext h.symm)
      have hhead_u : c5.wa "head" u.val = cur.wa "head" u.val := by
        simp [c5, c4, c3, c2, c1, charge_wa, storeW_wa, setW_wa, huval]
      rw [hhead_u]
      exact hrep_prev
  obtain ⟨r, hloop, hInvEnd⟩ := Runs.while_counted hexit hstep hInv0
  rcases hInvEnd with ⟨_, _, hcap, hcost, hwlen, hvlen, hw, hva, hwa_other, hadj⟩
  let st1 := r.charge 1
  have hrun_full : Runs Code.stmtBuildAdj s0 st1 :=
    Runs.seq hra (Runs.seq hrb (Runs.seqList_append
      (xs := fillLoopStmts "head" "n" "m")
      (ys := [Stmt.wset "e" (wl 0), Stmt.while (wv "e" <ʷ wv "m") edgeBody])
      (by simp [fillLoopStmts]) (by simp) hrc (Runs.seq hrd hloop)))
  refine ⟨st1, hrun_full, hcap,
    (hw "n" (by decide) (by decide)).trans hsc_n,
    (hw "m" (by decide) (by decide)).trans hsc_m,
    (hw "s" (by decide) (by decide)).trans hsc_s,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [charge_wlen, hwlen "src", hsc_wlen "src"]
    simp [sb, sa, s0, initState, allocW_wlen, charge_wlen]
  · rw [charge_wlen, hwlen "dst", hsc_wlen "dst"]
    simp [sb, sa, s0, initState, allocW_wlen, charge_wlen]
  · rw [charge_vlen, hvlen "w", hsc_vlen "w"]
    simp [sb, sa, s0, initState, allocW_vlen, charge_vlen]
  · rw [charge_wlen, hwlen "head", hsc_wlen "head", hsb_lhead]
  · rw [charge_wlen, hwlen "enext", hsc_wlen "enext"]
    simp [sb, sa, allocW_wlen, charge_wlen]
  · intro e
    rw [charge_wa, hwa_other "src" e.val (by decide) (by decide), hsc_wa_other "src" e.val (by decide)]
    simp [sb, sa, s0, initState, allocW_wa, charge_wa, e.isLt]
  · intro e
    rw [charge_wa, hwa_other "dst" e.val (by decide) (by decide), hsc_wa_other "dst" e.val (by decide)]
    simp [sb, sa, s0, initState, allocW_wa, charge_wa, e.isLt]
  · intro e
    rw [charge_va, hva "w" e.val, hsc_va "w" e.val]
    simp [sb, sa, s0, initState, allocW_va, charge_va, e.isLt]
  · intro u
    have hrep := hadj u
    rw [Nat.sub_zero, outEdgesPrefix_full] at hrep
    exact AdjListRep.congr_enext (st := r) (st' := st1) (fun _ _ => rfl) hrep
  · simp [st1, charge_cost, hcost]; omega

/-- Adjacency-list construction theorem for `Code.stmtBuildAdj`. -/
theorem run_buildAdj (G : Graph) (s : Fin G.n) :
    ∃ st1 : Memory,
      Runs Code.stmtBuildAdj (initState hollowDijkstraProgram G s) st1 ∧
      st1.cap = (G.n + G.m + 2) ^ 3 ∧
      st1.w "n" = G.n ∧
      st1.w "m" = G.m ∧
      st1.w "s" = s.val ∧
      st1.wlen "src" = G.m ∧
      st1.wlen "dst" = G.m ∧
      st1.vlen "w" = G.m ∧
      st1.wlen "head" = G.n ∧
      st1.wlen "enext" = G.m ∧
      (∀ e : Fin G.m, st1.wa "src" e.val = (G.src e).val) ∧
      (∀ e : Fin G.m, st1.wa "dst" e.val = (G.dst e).val) ∧
      (∀ e : Fin G.m, st1.va "w" e.val = G.w e) ∧
      (∀ u : Fin G.n, AdjListRep st1 G (st1.wa "head" u.val) (outEdges G u)) ∧
      st1.cost ≤ 6 * G.n + 8 * G.m + 10 := by
  obtain ⟨st1, hrun, hcap, hn, hm, hs, hls, hld, hlw, hlh, hle, hsrc, hdst, hw, hadj, hcost⟩ :=
    run_buildAdj_exact G s
  exact ⟨st1, hrun, hcap, hn, hm, hs, hls, hld, hlw, hlh, hle, hsrc, hdst, hw, hadj, by omega⟩

/-! ### Logarithm loop `while (1 < tmp) { tmp := tmp / 2; logNM := logNM + 1 }` -/

private def stmtLogLoop : Stmt :=
  Stmt.while (wl 1 <ʷ wv "tmp") (seqList [
    Stmt.wset "tmp" (wv "tmp" /ʷ wl 2),
    Stmt.wset "logNM" (wv "logNM" +ʷ wl 1)
  ])

private theorem run_log_loop {st : Memory} {t : ℕ}
    (ht1 : 1 ≤ t) (htmp : st.w "tmp" = t) (hlog0 : st.w "logNM" = 0)
    (hc2 : 2 < st.cap) (hlog_cap : Nat.log 2 t < st.cap) :
    ∃ st' : Memory,
      Runs stmtLogLoop st st' ∧
      st'.cap = st.cap ∧
      st'.cost = st.cost + 3 * Nat.log 2 t + 1 ∧
      st'.w "logNM" = Nat.log 2 t ∧
      (∀ r, r ≠ "tmp" → r ≠ "logNM" → st'.w r = st.w r) ∧
      (∀ r, st'.v r = st.v r) ∧
      (∀ a, st'.wlen a = st.wlen a) ∧
      (∀ a, st'.vlen a = st.vlen a) ∧
      (∀ a j, st'.wa a j = st.wa a j) ∧
      (∀ a j, st'.va a j = st.va a j) := by
  let L := Nat.log 2 t
  let Inv : ℕ → Memory → Prop := fun rem cur =>
    rem ≤ L ∧
    1 ≤ cur.w "tmp" ∧
    Nat.log 2 (cur.w "tmp") = rem ∧
    cur.w "logNM" = L - rem ∧
    cur.cap = st.cap ∧
    cur.cost = st.cost + 3 * (L - rem) ∧
    (∀ r, r ≠ "tmp" → r ≠ "logNM" → cur.w r = st.w r) ∧
    (∀ r, cur.v r = st.v r) ∧
    (∀ a, cur.wlen a = st.wlen a) ∧
    (∀ a, cur.vlen a = st.vlen a) ∧
    (∀ a j, cur.wa a j = st.wa a j) ∧
    (∀ a j, cur.va a j = st.va a j)
  have hInv0 : Inv L st :=
    ⟨le_rfl, htmp ▸ ht1, htmp ▸ rfl, by rw [Nat.sub_self, hlog0], rfl, by simp,
      fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hexit : ∀ cur, Inv 0 cur → evalW cur (wl 1 <ʷ wv "tmp") = some 0 := by
    intro cur hI
    rcases hI with ⟨_, htpos, hlog_eq, _, hcap, _, _, _, _, _, _, _⟩
    have hnotlt : ¬ (1 < cur.w "tmp") := by
      intro hlt
      have hge : 1 ≤ Nat.log 2 (cur.w "tmp") := by
        have hstep := Nat.log_of_one_lt_of_le (by norm_num : 1 < 2) (by omega : 2 ≤ cur.w "tmp")
        omega
      omega
    have h := evalW_lt (s := cur) (evalW_lit (by omega : 1 < cur.cap))
      (evalW_var cur "tmp") (by omega)
    simpa [wl, wv, hnotlt] using h
  have hstep : ∀ k cur, Inv (k + 1) cur →
      ∃ q r, evalW cur (wl 1 <ʷ wv "tmp") = some q ∧ q ≠ 0 ∧
        Runs (seqList [
          Stmt.wset "tmp" (wv "tmp" /ʷ wl 2),
          Stmt.wset "logNM" (wv "logNM" +ʷ wl 1)
        ]) (cur.charge 1) r ∧ Inv k r := by
    intro k cur hI
    rcases hI with ⟨hkL, htpos, hlog_eq, hlognm, hcap, hcost, hw, hv, hwlen, hvlen, hwa, hva⟩
    have hge2 : 2 ≤ cur.w "tmp" := by
      by_contra hlt
      have hle1 : cur.w "tmp" ≤ 1 := by omega
      have h0 : Nat.log 2 (cur.w "tmp") = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      omega
    have hlt1 : 1 < cur.w "tmp" := by omega
    have hcond : evalW cur (wl 1 <ʷ wv "tmp") = some 1 := by
      have h := evalW_lt (s := cur) (evalW_lit (by omega : 1 < cur.cap))
        (evalW_var cur "tmp") (by omega)
      simpa [wl, wv, hlt1] using h
    let c1 := cur.charge 1
    let c2 := (c1.setW "tmp" (cur.w "tmp" / 2)).charge 1
    let c3 := (c2.setW "logNM" (L - (k + 1) + 1)).charge 1
    have hst1 : Runs (Stmt.wset "tmp" (wv "tmp" /ʷ wl 2)) c1 c2 := by
      refine Runs.wset ?_
      change evalW c1 (WExpr.div (WExpr.var "tmp") (WExpr.lit 2)) = some (cur.w "tmp" / 2)
      have hc1_cap : c1.cap = st.cap := hcap
      exact evalW_div (by simp [c1, charge_w]) (evalW_lit (by omega)) (by omega)
    have hst2 : Runs (Stmt.wset "logNM" (wv "logNM" +ʷ wl 1)) c2 c3 := by
      refine Runs.wset ?_
      change evalW c2 (WExpr.add (WExpr.var "logNM") (WExpr.lit 1)) = some (L - (k + 1) + 1)
      have hc2_cap : c2.cap = st.cap := hcap
      exact evalW_add (by simp [c2, c1, charge_w, setW_w, hlognm])
        (evalW_lit (by omega)) (by omega)
    have hlog_div : Nat.log 2 (cur.w "tmp" / 2) = k := by
      have h := Nat.log_of_one_lt_of_le (by norm_num : 1 < 2) hge2
      omega
    have hsub : L - k = L - (k + 1) + 1 := by omega
    refine ⟨1, c3, hcond, by omega, Runs.seq hst1 hst2, ?_⟩
    refine ⟨by omega,
      by simp [c3, c2, c1, charge_w, setW_w]; omega,
      by simp [c3, c2, c1, charge_w, setW_w, hlog_div],
      by simp [c3, charge_w, setW_w, hsub],
      by simp [c3, c2, c1, charge_cap, setW_cap, hcap],
      by simp [c3, c2, c1, charge_cost, setW_cost, hcost]; omega,
      fun r hrt hrl => by simp [c3, c2, c1, charge_w, setW_w, hrt, hrl, hw r hrt hrl],
      fun r => by simp [c3, c2, c1, charge_v, setW_v, hv r],
      fun a => by simp [c3, c2, c1, charge_wlen, setW_wlen, hwlen a],
      fun a => by simp [c3, c2, c1, charge_vlen, setW_vlen, hvlen a],
      fun a j => by simp [c3, c2, c1, charge_wa, setW_wa, hwa a j],
      fun a j => by simp [c3, c2, c1, charge_va, setW_va, hva a j]⟩
  obtain ⟨r, hloop, hInvEnd⟩ := Runs.while_counted hexit hstep hInv0
  rcases hInvEnd with ⟨_, _, _, hlognm, hcap, hcost, hw, hv, hwlen, hvlen, hwa, hva⟩
  refine ⟨r.charge 1, hloop, hcap, by simp [charge_cost, hcost, L],
    by simpa [charge_w, L] using hlognm, hw, hv, hwlen, hvlen, hwa, hva⟩

/-! ### Helper lemmas for straight-line chunks of `Code.stmtSetup` -/

private def setupDistLogStmts : List Stmt := [
  Stmt.walloc "reach" (wv "n"),
  Stmt.walloc "settled" (wv "n"),
  Stmt.valloc "dist" (wv "n"),
  Stmt.wset "logNM" (wl 0),
  Stmt.wset "tmp" (wv "n" +ʷ wv "m" +ʷ wl 1)
]

private theorem run_setup_dist_log {st1 : Memory} {n m : ℕ}
    (hn : st1.w "n" = n) (hm : st1.w "m" = m) (hcap : n + m + 1 < st1.cap) :
    ∃ st2 : Memory,
      Runs (seqList setupDistLogStmts) st1 st2 ∧
      st2.cap = st1.cap ∧
      st2.cost = st1.cost + 3 * n + 5 ∧
      st2.w "logNM" = 0 ∧
      st2.w "tmp" = n + m + 1 ∧
      (∀ r, r ≠ "logNM" → r ≠ "tmp" → st2.w r = st1.w r) ∧
      (∀ r, st2.v r = st1.v r) ∧
      st2.wlen "reach" = n ∧
      st2.wlen "settled" = n ∧
      st2.vlen "dist" = n ∧
      (∀ a, a ≠ "reach" → a ≠ "settled" → st2.wlen a = st1.wlen a) ∧
      (∀ a, a ≠ "dist" → st2.vlen a = st1.vlen a) ∧
      (∀ j, st2.wa "reach" j = 0) ∧
      (∀ j, st2.wa "settled" j = 0) ∧
      (∀ a j, a ≠ "reach" → a ≠ "settled" → st2.wa a j = st1.wa a j) ∧
      (∀ a j, a ≠ "dist" → st2.va a j = st1.va a j) := by
  let s1 := (st1.allocW "reach" n).charge (n + 1)
  have h1 : Runs (Stmt.walloc "reach" (wv "n")) st1 s1 :=
    Runs.walloc (by simp [wv, hn])
  let s2 := (s1.allocW "settled" n).charge (n + 1)
  have h2 : Runs (Stmt.walloc "settled" (wv "n")) s1 s2 :=
    Runs.walloc (by simp [s1, wv, allocW_w, charge_w, hn])
  let s3 := (s2.allocV "dist" n 0).charge (n + 1)
  have h3 : Runs (Stmt.valloc "dist" (wv "n")) s2 s3 :=
    Runs.valloc (by simp [s2, s1, wv, allocW_w, charge_w, hn])
  let s4 := (s3.setW "logNM" 0).charge 1
  have h4 : Runs (Stmt.wset "logNM" (wl 0)) s3 s4 :=
    Runs.wset (evalW_lit (by show 0 < st1.cap; omega))
  let s5 := (s4.setW "tmp" (n + m + 1)).charge 1
  have h5 : Runs (Stmt.wset "tmp" (wv "n" +ʷ wv "m" +ʷ wl 1)) s4 s5 := by
    refine Runs.wset ?_
    change evalW s4 (WExpr.add (WExpr.add (WExpr.var "n") (WExpr.var "m")) (WExpr.lit 1)) =
      some (n + m + 1)
    have hcap4 : s4.cap = st1.cap := rfl
    have hnm : evalW s4 (WExpr.add (WExpr.var "n") (WExpr.var "m")) = some (n + m) :=
      evalW_add
        (by simp [s4, s3, s2, s1, setW_w, allocV_w, allocW_w, charge_w, hn])
        (by simp [s4, s3, s2, s1, setW_w, allocV_w, allocW_w, charge_w, hm])
        (by omega)
    exact evalW_add hnm (evalW_lit (by omega)) (by omega)
  refine ⟨s5, Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 h5))),
    rfl,
    by simp only [s5, s4, s3, s2, s1, setW_cost, allocV_cost, allocW_cost, charge_cost]; ring,
    by simp [s5, s4, setW_w, charge_w],
    by simp [s5, setW_w, charge_w],
    fun r hrl hrt => by
      simp [s5, s4, s3, s2, s1, setW_w, allocV_w, allocW_w, charge_w, hrl, hrt],
    fun _ => rfl,
    by simp [s5, s4, s3, s2, s1, setW_wlen, allocV_wlen, allocW_wlen, charge_wlen],
    by simp [s5, s4, s3, s2, s1, setW_wlen, allocV_wlen, allocW_wlen, charge_wlen],
    by simp [s5, s4, s3, setW_vlen, allocV_vlen, charge_vlen],
    fun a h1 h2 => by
      simp [s5, s4, s3, s2, s1, setW_wlen, allocV_wlen, allocW_wlen, charge_wlen, h1, h2],
    fun a h1 => by
      simp [s5, s4, s3, s2, s1, setW_vlen, allocV_vlen, allocW_vlen, charge_vlen, h1],
    fun j => by
      simp [s5, s4, s3, s2, s1, setW_wa, allocV_wa, allocW_wa, charge_wa],
    fun j => by
      simp [s5, s4, s3, s2, s1, setW_wa, allocV_wa, allocW_wa, charge_wa],
    fun a j h1 h2 => by
      simp [s5, s4, s3, s2, s1, setW_wa, allocV_wa, allocW_wa, charge_wa, h1, h2],
    fun a j h1 => by
      simp [s5, s4, s3, s2, s1, setW_va, allocV_va, allocW_va, charge_va, h1]⟩

private def setupCapsAlloc1Stmts : List Stmt := [
  Stmt.wset "maxRankCap" (wl 2 *ʷ wv "logNM" +ʷ wl 4),
  Stmt.wset "nodeCap" (wv "n" +ʷ wv "m" +ʷ wl 1),
  Stmt.wset "NONE" (wv "nodeCap"),
  Stmt.walloc "item" (wv "nodeCap"),
  Stmt.valloc "key" (wv "nodeCap"),
  Stmt.walloc "rank" (wv "nodeCap"),
  Stmt.walloc "child" (wv "nodeCap")
]

private theorem run_setup_caps_alloc1 {st3 : Memory} {n m L : ℕ}
    (hn : st3.w "n" = n) (hm : st3.w "m" = m) (hL : st3.w "logNM" = L)
    (hc4 : 4 < st3.cap) (hK : n + m + 1 < st3.cap) (hR : 2 * L + 4 < st3.cap) :
    ∃ st3b : Memory,
      Runs (seqList setupCapsAlloc1Stmts) st3 st3b ∧
      st3b.cap = st3.cap ∧
      st3b.cost = st3.cost + 4 * (n + m + 1) + 7 ∧
      st3b.w "maxRankCap" = 2 * L + 4 ∧
      st3b.w "nodeCap" = n + m + 1 ∧
      st3b.w "NONE" = n + m + 1 ∧
      (∀ r, r ≠ "maxRankCap" → r ≠ "nodeCap" → r ≠ "NONE" → st3b.w r = st3.w r) ∧
      (∀ r, st3b.v r = st3.v r) ∧
      st3b.wlen "item" = n + m + 1 ∧
      st3b.vlen "key" = n + m + 1 ∧
      st3b.wlen "rank" = n + m + 1 ∧
      st3b.wlen "child" = n + m + 1 ∧
      (∀ a, a ≠ "item" → a ≠ "rank" → a ≠ "child" → st3b.wlen a = st3.wlen a) ∧
      (∀ a, a ≠ "key" → st3b.vlen a = st3.vlen a) ∧
      (∀ a j, a ≠ "item" → a ≠ "rank" → a ≠ "child" → st3b.wa a j = st3.wa a j) ∧
      (∀ a j, a ≠ "key" → st3b.va a j = st3.va a j) := by
  let K := n + m + 1
  let R := 2 * L + 4
  let s1 := (st3.setW "maxRankCap" R).charge 1
  have h1 : Runs (Stmt.wset "maxRankCap" (wl 2 *ʷ wv "logNM" +ʷ wl 4)) st3 s1 := by
    refine Runs.wset ?_
    change evalW st3 (WExpr.add (WExpr.mul (WExpr.lit 2) (WExpr.var "logNM")) (WExpr.lit 4)) = some R
    have hmul : evalW st3 (WExpr.mul (WExpr.lit 2) (WExpr.var "logNM")) = some (2 * L) :=
      evalW_mul (evalW_lit (by omega)) (by simp [hL]) (by omega)
    exact evalW_add hmul (evalW_lit (by omega)) (by omega)
  let s2 := (s1.setW "nodeCap" K).charge 1
  have h2 : Runs (Stmt.wset "nodeCap" (wv "n" +ʷ wv "m" +ʷ wl 1)) s1 s2 := by
    refine Runs.wset ?_
    change evalW s1 (WExpr.add (WExpr.add (WExpr.var "n") (WExpr.var "m")) (WExpr.lit 1)) = some K
    have hc1 : s1.cap = st3.cap := rfl
    have hnm : evalW s1 (WExpr.add (WExpr.var "n") (WExpr.var "m")) = some (n + m) :=
      evalW_add
        (by simp [s1, setW_w, charge_w, hn])
        (by simp [s1, setW_w, charge_w, hm]) (by omega)
    exact evalW_add hnm (evalW_lit (by omega)) (by omega)
  let s3 := (s2.setW "NONE" K).charge 1
  have h3 : Runs (Stmt.wset "NONE" (wv "nodeCap")) s2 s3 :=
    Runs.wset (by simp [s2, wv, setW_w, charge_w])
  let s4 := (s3.allocW "item" K).charge (K + 1)
  have h4 : Runs (Stmt.walloc "item" (wv "nodeCap")) s3 s4 :=
    Runs.walloc (by simp [s3, s2, wv, setW_w, charge_w])
  let s5 := (s4.allocV "key" K 0).charge (K + 1)
  have h5 : Runs (Stmt.valloc "key" (wv "nodeCap")) s4 s5 :=
    Runs.valloc (by simp [s4, s3, s2, wv, allocW_w, setW_w, charge_w])
  let s6 := (s5.allocW "rank" K).charge (K + 1)
  have h6 : Runs (Stmt.walloc "rank" (wv "nodeCap")) s5 s6 :=
    Runs.walloc (by simp [s5, s4, s3, s2, wv, allocV_w, allocW_w, setW_w, charge_w])
  let s7 := (s6.allocW "child" K).charge (K + 1)
  have h7 : Runs (Stmt.walloc "child" (wv "nodeCap")) s6 s7 :=
    Runs.walloc (by simp [s6, s5, s4, s3, s2, wv, allocV_w, allocW_w, setW_w, charge_w])
  have hcost : s7.cost = st3.cost + 4 * (n + m + 1) + 7 := by
    simp only [s7, s6, s5, s4, s3, s2, s1, K, allocV_cost, allocW_cost, setW_cost, charge_cost]
    ring
  refine ⟨s7,
    Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 (Runs.seq h5 (Runs.seq h6 h7))))),
    by simp only [s7, s6, s5, s4, s3, s2, s1, allocV_cap, allocW_cap, setW_cap, charge_cap],
    hcost,
    by simp [s7, s6, s5, s4, s3, s2, s1, R, allocV_w, allocW_w, setW_w, charge_w],
    by simp [s7, s6, s5, s4, s3, s2, K, allocV_w, allocW_w, setW_w, charge_w],
    by simp [s7, s6, s5, s4, s3, K, allocV_w, allocW_w, setW_w, charge_w],
    fun r hr1 hr2 hr3 => by
      simp [s7, s6, s5, s4, s3, s2, s1, allocV_w, allocW_w, setW_w, charge_w, hr1, hr2, hr3],
    fun _ => rfl,
    by simp [s7, s6, s5, s4, K, allocV_wlen, allocW_wlen, charge_wlen],
    by simp [s7, s6, s5, K, allocV_vlen, allocW_vlen, charge_vlen],
    by simp [s7, s6, K, allocW_wlen, charge_wlen],
    by simp [s7, K, allocW_wlen, charge_wlen],
    fun a ha1 ha2 ha3 => by
      simp [s7, s6, s5, s4, s3, s2, s1, allocV_wlen, allocW_wlen, setW_wlen, charge_wlen,
        ha1, ha2, ha3],
    fun a ha1 => by
      simp [s7, s6, s5, s4, s3, s2, s1, allocV_vlen, allocW_vlen, setW_vlen, charge_vlen, ha1],
    fun a j ha1 ha2 ha3 => by
      simp [s7, s6, s5, s4, s3, s2, s1, allocV_wa, allocW_wa, setW_wa, charge_wa, ha1, ha2, ha3],
    fun a j ha1 => by
      simp [s7, s6, s5, s4, s3, s2, s1, allocV_va, allocW_va, setW_va, charge_va, ha1]⟩

private def setupAlloc2Stmts : List Stmt := [
  Stmt.walloc "next" (wv "nodeCap"),
  Stmt.walloc "isRoot" (wv "nodeCap"),
  Stmt.walloc "pos" (wv "n"),
  Stmt.walloc "roots" (wv "nodeCap"),
  Stmt.walloc "L" (wv "nodeCap"),
  Stmt.walloc "A" (wv "maxRankCap")
]

private theorem run_setup_alloc2 {st3b : Memory} {n K R : ℕ}
    (hn : st3b.w "n" = n) (hK : st3b.w "nodeCap" = K) (hR : st3b.w "maxRankCap" = R) :
    ∃ st4 : Memory,
      Runs (seqList setupAlloc2Stmts) st3b st4 ∧
      st4.cap = st3b.cap ∧
      st4.cost = st3b.cost + 4 * K + n + R + 6 ∧
      (∀ r, st4.w r = st3b.w r) ∧
      (∀ r, st4.v r = st3b.v r) ∧
      st4.wlen "next" = K ∧
      st4.wlen "isRoot" = K ∧
      st4.wlen "pos" = n ∧
      st4.wlen "roots" = K ∧
      st4.wlen "L" = K ∧
      st4.wlen "A" = R ∧
      (∀ a, a ≠ "next" → a ≠ "isRoot" → a ≠ "pos" → a ≠ "roots" → a ≠ "L" → a ≠ "A" →
        st4.wlen a = st3b.wlen a) ∧
      (∀ a, st4.vlen a = st3b.vlen a) ∧
      (∀ a j, a ≠ "next" → a ≠ "isRoot" → a ≠ "pos" → a ≠ "roots" → a ≠ "L" → a ≠ "A" →
        st4.wa a j = st3b.wa a j) ∧
      (∀ a j, st4.va a j = st3b.va a j) := by
  let s1 := (st3b.allocW "next" K).charge (K + 1)
  have h1 : Runs (Stmt.walloc "next" (wv "nodeCap")) st3b s1 :=
    Runs.walloc (by simp [wv, hK])
  let s2 := (s1.allocW "isRoot" K).charge (K + 1)
  have h2 : Runs (Stmt.walloc "isRoot" (wv "nodeCap")) s1 s2 :=
    Runs.walloc (by simp [s1, wv, allocW_w, charge_w, hK])
  let s3 := (s2.allocW "pos" n).charge (n + 1)
  have h3 : Runs (Stmt.walloc "pos" (wv "n")) s2 s3 :=
    Runs.walloc (by simp [s2, s1, wv, allocW_w, charge_w, hn])
  let s4 := (s3.allocW "roots" K).charge (K + 1)
  have h4 : Runs (Stmt.walloc "roots" (wv "nodeCap")) s3 s4 :=
    Runs.walloc (by simp [s3, s2, s1, wv, allocW_w, charge_w, hK])
  let s5 := (s4.allocW "L" K).charge (K + 1)
  have h5 : Runs (Stmt.walloc "L" (wv "nodeCap")) s4 s5 :=
    Runs.walloc (by simp [s4, s3, s2, s1, wv, allocW_w, charge_w, hK])
  let s6 := (s5.allocW "A" R).charge (R + 1)
  have h6 : Runs (Stmt.walloc "A" (wv "maxRankCap")) s5 s6 :=
    Runs.walloc (by simp [s5, s4, s3, s2, s1, wv, allocW_w, charge_w, hR])
  have hcost : s6.cost = st3b.cost + 4 * K + n + R + 6 := by
    simp only [s6, s5, s4, s3, s2, s1, allocW_cost, charge_cost]
    ring
  refine ⟨s6, Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 (Runs.seq h5 h6)))),
    by simp only [s6, s5, s4, s3, s2, s1, allocW_cap, charge_cap],
    hcost,
    fun r => by simp only [s6, s5, s4, s3, s2, s1, allocW_w, charge_w],
    fun r => by simp only [s6, s5, s4, s3, s2, s1, allocW_v, charge_v],
    by simp [s6, s5, s4, s3, s2, s1, allocW_wlen, charge_wlen],
    by simp [s6, s5, s4, s3, s2, allocW_wlen, charge_wlen],
    by simp [s6, s5, s4, s3, allocW_wlen, charge_wlen],
    by simp [s6, s5, s4, allocW_wlen, charge_wlen],
    by simp [s6, s5, allocW_wlen, charge_wlen],
    by simp [s6, allocW_wlen, charge_wlen],
    fun a h1 h2 h3 h4 h5 h6 => by
      simp [s6, s5, s4, s3, s2, s1, allocW_wlen, charge_wlen, h1, h2, h3, h4, h5, h6],
    fun a => by simp only [s6, s5, s4, s3, s2, s1, allocW_vlen, charge_vlen],
    fun a j h1 h2 h3 h4 h5 h6 => by
      simp [s6, s5, s4, s3, s2, s1, allocW_wa, charge_wa, h1, h2, h3, h4, h5, h6],
    fun a j => by simp only [s6, s5, s4, s3, s2, s1, allocW_va, charge_va]⟩

private def setupTailStmts : List Stmt := [
  Stmt.wset "nextFree" (wl 0),
  Stmt.wset "rootsLen" (wl 0),
  Stmt.wset "minIdx" (wv "NONE")
]

private theorem run_setup_tail {st6 : Memory} {noneVal : ℕ}
    (hNONE : st6.w "NONE" = noneVal) (hc0 : 0 < st6.cap) :
    ∃ st0 : Memory,
      Runs (seqList setupTailStmts) st6 st0 ∧
      st0.cap = st6.cap ∧
      st0.cost = st6.cost + 3 ∧
      st0.w "nextFree" = 0 ∧
      st0.w "rootsLen" = 0 ∧
      st0.w "minIdx" = noneVal ∧
      (∀ r, r ≠ "nextFree" → r ≠ "rootsLen" → r ≠ "minIdx" → st0.w r = st6.w r) ∧
      (∀ r, st0.v r = st6.v r) ∧
      (∀ a, st0.wlen a = st6.wlen a) ∧
      (∀ a, st0.vlen a = st6.vlen a) ∧
      (∀ a j, st0.wa a j = st6.wa a j) ∧
      (∀ a j, st0.va a j = st6.va a j) := by
  let s1 := (st6.setW "nextFree" 0).charge 1
  have h1 : Runs (Stmt.wset "nextFree" (wl 0)) st6 s1 :=
    Runs.wset (evalW_lit hc0)
  let s2 := (s1.setW "rootsLen" 0).charge 1
  have h2 : Runs (Stmt.wset "rootsLen" (wl 0)) s1 s2 :=
    Runs.wset (evalW_lit (by show 0 < st6.cap; exact hc0))
  let s3 := (s2.setW "minIdx" noneVal).charge 1
  have h3 : Runs (Stmt.wset "minIdx" (wv "NONE")) s2 s3 :=
    Runs.wset (by simp [s2, s1, wv, setW_w, charge_w, hNONE])
  refine ⟨s3, Runs.seq h1 (Runs.seq h2 h3),
    rfl,
    by simp [s3, s2, s1, setW_cost, charge_cost],
    by simp [s3, s2, s1, setW_w, charge_w],
    by simp [s3, s2, setW_w, charge_w],
    by simp [s3, setW_w, charge_w],
    fun r h1 h2 h3 => by simp [s3, s2, s1, setW_w, charge_w, h1, h2, h3],
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private def setupPreInsertStmts : List Stmt := [
  Stmt.wstore "reach" (wv "s") (wl 1),
  Stmt.vstore "dist" (wv "s") VExpr.zero,
  Stmt.wset "v_ins" (wv "s"),
  Stmt.vset "k_ins" VExpr.zero
]

private theorem run_setup_pre_insert {st0 : Memory} {sval : ℕ}
    (hs : st0.w "s" = sval) (hc1 : 1 < st0.cap)
    (hreach : sval < st0.wlen "reach") (hdist : sval < st0.vlen "dist") :
    ∃ st_pre : Memory,
      Runs (seqList setupPreInsertStmts) st0 st_pre ∧
      st_pre.cap = st0.cap ∧
      st_pre.cost = st0.cost + 4 ∧
      (∀ a, st_pre.wlen a = st0.wlen a) ∧
      (∀ a, st_pre.vlen a = st0.vlen a) ∧
      st_pre.w "v_ins" = sval ∧
      (∀ r, r ≠ "v_ins" → st_pre.w r = st0.w r) ∧
      st_pre.v "k_ins" = 0 ∧
      (∀ r, r ≠ "k_ins" → st_pre.v r = st0.v r) ∧
      st_pre.wa "reach" sval = 1 ∧
      (∀ a i, (a ≠ "reach" ∨ i ≠ sval) → st_pre.wa a i = st0.wa a i) ∧
      st_pre.va "dist" sval = 0 ∧
      (∀ a i, (a ≠ "dist" ∨ i ≠ sval) → st_pre.va a i = st0.va a i) := by
  let sp1 := (st0.storeW "reach" sval 1).charge 1
  have hp1 : Runs (Stmt.wstore "reach" (wv "s") (wl 1)) st0 sp1 :=
    Runs.wstore (by simp [wv, hs]) (evalW_lit hc1) hreach
  let sp2 := (sp1.storeV "dist" sval 0).charge 1
  have hp2 : Runs (Stmt.vstore "dist" (wv "s") VExpr.zero) sp1 sp2 :=
    Runs.vstore (by simp [sp1, wv, storeW_w, charge_w, hs]) (evalV_zero sp1) hdist
  let sp3 := (sp2.setW "v_ins" sval).charge 1
  have hp3 : Runs (Stmt.wset "v_ins" (wv "s")) sp2 sp3 :=
    Runs.wset (by simp [sp2, sp1, wv, storeV_w, storeW_w, charge_w, hs])
  let st_pre := (sp3.setV "k_ins" 0).charge 1
  have hp4 : Runs (Stmt.vset "k_ins" VExpr.zero) sp3 st_pre :=
    Runs.vset (evalV_zero sp3)
  refine ⟨st_pre, Runs.seq hp1 (Runs.seq hp2 (Runs.seq hp3 hp4)),
    rfl,
    by simp [st_pre, sp3, sp2, sp1, setV_cost, setW_cost, storeV_cost, storeW_cost, charge_cost],
    fun _ => rfl, fun _ => rfl,
    by simp [st_pre, sp3, setV_w, setW_w, charge_w],
    fun r hr => by
      simp [st_pre, sp3, sp2, sp1, setV_w, setW_w, storeV_w, storeW_w, charge_w, hr],
    by simp [st_pre, setV_v, charge_v],
    fun r hr => by
      simp [st_pre, sp3, sp2, sp1, setV_v, setW_v, storeV_v, storeW_v, charge_v, hr],
    by simp [st_pre, sp3, sp2, sp1, setV_wa, setW_wa, storeV_wa, storeW_wa, charge_wa],
    fun a i h => by
      rcases h with ha | hi
      · simp [st_pre, sp3, sp2, sp1, setV_wa, setW_wa, storeV_wa, storeW_wa, charge_wa, ha]
      · simp [st_pre, sp3, sp2, sp1, setV_wa, setW_wa, storeV_wa, storeW_wa, charge_wa, hi],
    by simp [st_pre, sp3, sp2, setV_va, setW_va, storeV_va, charge_va],
    fun a i h => by
      rcases h with ha | hi
      · simp [st_pre, sp3, sp2, sp1, setV_va, setW_va, storeV_va, storeW_va, charge_va, ha]
      · simp [st_pre, sp3, sp2, sp1, setV_va, setW_va, storeV_va, storeW_va, charge_va, hi]⟩

/-! ### `stmtSetupEmpty` and `run_setup_before_insert` -/

/-- The list of statements in `Code.stmtSetup` up to and including `Stmt.wset "minIdx" (wv "NONE")`. -/
def setupEmptyStmts : List Stmt := [
  stmtBuildAdj,
  Stmt.walloc "reach" (wv "n"),
  Stmt.walloc "settled" (wv "n"),
  Stmt.valloc "dist" (wv "n"),
  Stmt.wset "logNM" (wl 0),
  Stmt.wset "tmp" (wv "n" +ʷ wv "m" +ʷ wl 1),
  Stmt.while (wl 1 <ʷ wv "tmp") (seqList [
    Stmt.wset "tmp" (wv "tmp" /ʷ wl 2),
    Stmt.wset "logNM" (wv "logNM" +ʷ wl 1)
  ]),
  Stmt.wset "maxRankCap" (wl 2 *ʷ wv "logNM" +ʷ wl 4),
  Stmt.wset "nodeCap" (wv "n" +ʷ wv "m" +ʷ wl 1),
  Stmt.wset "NONE" (wv "nodeCap"),
  Stmt.walloc "item" (wv "nodeCap"),
  Stmt.valloc "key" (wv "nodeCap"),
  Stmt.walloc "rank" (wv "nodeCap"),
  Stmt.walloc "child" (wv "nodeCap"),
  Stmt.walloc "next" (wv "nodeCap"),
  Stmt.walloc "isRoot" (wv "nodeCap"),
  Stmt.walloc "pos" (wv "n"),
  Stmt.walloc "roots" (wv "nodeCap"),
  Stmt.walloc "L" (wv "nodeCap"),
  Stmt.walloc "A" (wv "maxRankCap"),
  Stmt.wset "i" (wl 0),
  Stmt.while (wv "i" <ʷ wv "n") (seqList [
    Stmt.wstore "pos" (wv "i") (wv "NONE"),
    Stmt.wset "i" (wv "i" +ʷ wl 1)
  ]),
  Stmt.wset "i" (wl 0),
  Stmt.while (wv "i" <ʷ wv "maxRankCap") (seqList [
    Stmt.wstore "A" (wv "i") (wv "NONE"),
    Stmt.wset "i" (wv "i" +ʷ wl 1)
  ]),
  Stmt.wset "nextFree" (wl 0),
  Stmt.wset "rootsLen" (wl 0),
  Stmt.wset "minIdx" (wv "NONE")
]

/-- All statements of `Code.stmtSetup` before the final 5 statements (setting `reach[s]`,
    `dist[s]`, `v_ins`, `k_ins`, and calling `stmtInsert`). -/
def stmtSetupEmpty : Stmt := seqList setupEmptyStmts

private theorem setupEmptyStmts_eq :
    setupEmptyStmts =
      (((((([stmtBuildAdj] ++ setupDistLogStmts) ++ [stmtLogLoop]) ++
        setupCapsAlloc1Stmts) ++ setupAlloc2Stmts) ++
        fillLoopStmts "pos" "n" "NONE") ++
        fillLoopStmts "A" "maxRankCap" "NONE") ++
        setupTailStmts := rfl

private theorem stmtSetup_eq :
    Code.stmtSetup = seqList ((setupEmptyStmts ++ setupPreInsertStmts) ++ [Code.stmtInsert]) := rfl

/-- Complete specification of the intermediate empty-heap state `st0` (after `stmtSetupEmpty`)
    and pre-insert state `st_pre` (right before `Code.stmtInsert`). -/
structure SetupBeforeInsert (G : Graph) (s : Fin G.n) (st0 st_pre : Memory) : Prop where
  runs_empty : Runs stmtSetupEmpty (initState hollowDijkstraProgram G s) st0
  compose : ∀ st_final, Runs Code.stmtInsert st_pre st_final →
    Runs Code.stmtSetup (initState hollowDijkstraProgram G s) st_final
  gm0 : GraphMem G st0
  gm_pre : GraphMem G st_pre
  heap0 : HeapInv G st0 []
  nextFree0 : st0.w "nextFree" = 0
  reach0 : ∀ v : Fin G.n, st0.wa "reach" v.val = 0
  settled0 : ∀ v : Fin G.n, st0.wa "settled" v.val = 0
  settled_pre : ∀ v : Fin G.n, st_pre.wa "settled" v.val = 0
  memLabels_pre : memLabels G st_pre = initLabels s
  pre_cap : st_pre.cap = st0.cap
  pre_wlen : ∀ a, st_pre.wlen a = st0.wlen a
  pre_vlen : ∀ a, st_pre.vlen a = st0.vlen a
  pre_w_vins : st_pre.w "v_ins" = s.val
  pre_w_other : ∀ r, r ≠ "v_ins" → st_pre.w r = st0.w r
  pre_v_kins : st_pre.v "k_ins" = 0
  pre_v_other : ∀ r, r ≠ "k_ins" → st_pre.v r = st0.v r
  pre_wa_reach_s : st_pre.wa "reach" s.val = 1
  pre_wa_other : ∀ a i, (a ≠ "reach" ∨ i ≠ s.val) → st_pre.wa a i = st0.wa a i
  pre_va_dist_s : st_pre.va "dist" s.val = 0
  pre_va_other : ∀ a i, (a ≠ "dist" ∨ i ≠ s.val) → st_pre.va a i = st0.va a i
  pre_cost : st_pre.cost = st0.cost + 4
  cost_pre_le : st_pre.cost ≤ 30 * (G.n + G.m + 1) + 20 * (Nat.log 2 (G.n + G.m + 1) + 1)

private theorem setup_cost_arith {n m L : ℕ} (hn : 0 < n) :
    (((((4 * n + 6 * m + 6) + 3 * n + 5) + 3 * L + 1) + 4 * (n + m + 1) + 7) +
      4 * (n + m + 1) + n + (2 * L + 4) + 6 + 3 * n + 2 + 3 * (2 * L + 4) + 2 + 3) + 4 ≤
      30 * (n + m + 1) + 20 * (L + 1) := by
  omega

theorem run_setup_before_insert (G : Graph) (s : Fin G.n) :
    ∃ st0 st_pre : Memory, SetupBeforeInsert G s st0 st_pre := by
  have hn : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  obtain ⟨hc4, hnm_cap, hrank_cap⟩ := init_cap_bounds hn
  have h0_cap : 0 < (G.n + G.m + 2) ^ 3 := by omega
  have h1_cap_lt : 1 < (G.n + G.m + 2) ^ 3 := by omega
  have h2_cap_lt : 2 < (G.n + G.m + 2) ^ 3 := by omega
  have hn_cap : G.n < (G.n + G.m + 2) ^ 3 := by omega
  have hlog_cap : Nat.log 2 (G.n + G.m + 1) < (G.n + G.m + 2) ^ 3 := by omega
  have ht1 : 1 ≤ G.n + G.m + 1 := by omega
  -- Part 1: stmtBuildAdj
  obtain ⟨st1, hrun1, h1_cap, h1_n, h1_m, h1_s, h1_lsrc, h1_ldst, h1_lw, h1_lhead, h1_lenext,
    h1_src, h1_dst, h1_w, h1_adj, h1_cost⟩ := run_buildAdj_exact G s
  -- Part 2: allocate reach, settled, dist; set logNM, tmp
  obtain ⟨st2, hrun2, h2_cap, h2_cost, h2_log0, h2_tmp, h2_w, _,
    h2_lreach, h2_lsettled, h2_ldist, h2_wlen, h2_vlen,
    h2_reach0, h2_settled0, h2_wa, h2_va⟩ :=
    run_setup_dist_log h1_n h1_m (by rw [h1_cap]; exact hnm_cap)
  have h2_cap_eq : st2.cap = (G.n + G.m + 2) ^ 3 := h2_cap.trans h1_cap
  -- Part 3: logNM while loop
  obtain ⟨st3, hrun3, h3_cap, h3_cost, h3_logNM, h3_w, _, h3_wlen, h3_vlen, h3_wa, h3_va⟩ :=
    run_log_loop (st := st2) (t := G.n + G.m + 1) ht1 h2_tmp h2_log0
      (by rw [h2_cap_eq]; exact h2_cap_lt) (by rw [h2_cap_eq]; exact hlog_cap)
  have h3_cap_eq : st3.cap = (G.n + G.m + 2) ^ 3 := h3_cap.trans h2_cap_eq
  have h3_n : st3.w "n" = G.n := (h3_w "n" (by decide) (by decide)).trans
    ((h2_w "n" (by decide) (by decide)).trans h1_n)
  have h3_m : st3.w "m" = G.m := (h3_w "m" (by decide) (by decide)).trans
    ((h2_w "m" (by decide) (by decide)).trans h1_m)
  have h3_s : st3.w "s" = s.val := (h3_w "s" (by decide) (by decide)).trans
    ((h2_w "s" (by decide) (by decide)).trans h1_s)
  -- Part 4a: maxRankCap, nodeCap, NONE, item, key, rank, child
  obtain ⟨st3b, hrun3b, h3b_cap, h3b_cost, h3b_maxRankCap, h3b_nodeCap, h3b_NONE, h3b_w, _,
    h3b_litem, h3b_lkey, h3b_lrank, h3b_lchild, h3b_wlen, h3b_vlen, h3b_wa, h3b_va⟩ :=
    run_setup_caps_alloc1 h3_n h3_m h3_logNM
      (by rw [h3_cap_eq]; exact hc4)
      (by rw [h3_cap_eq]; exact hnm_cap)
      (by rw [h3_cap_eq]; exact hrank_cap)
  have h3b_n : st3b.w "n" = G.n :=
    (h3b_w "n" (by decide) (by decide) (by decide)).trans h3_n
  -- Part 4b: next, isRoot, pos, roots, L, A
  obtain ⟨st4, hrun4b, h4_cap, h4_cost, h4_w, _,
    h4_lnext, h4_lisRoot, h4_lpos, h4_lroots, h4_lL, h4_lA,
    h4_wlen, h4_vlen, h4_wa, h4_va⟩ :=
    run_setup_alloc2 h3b_n h3b_nodeCap h3b_maxRankCap
  have h4_cap_eq : st4.cap = (G.n + G.m + 2) ^ 3 := h4_cap.trans (h3b_cap.trans h3_cap_eq)
  have h4_n : st4.w "n" = G.n := (h4_w "n").trans h3b_n
  have h4_maxRankCap : st4.w "maxRankCap" = 2 * Nat.log 2 (G.n + G.m + 1) + 4 :=
    (h4_w "maxRankCap").trans h3b_maxRankCap
  have h4_NONE : st4.w "NONE" = G.n + G.m + 1 := (h4_w "NONE").trans h3b_NONE
  -- Part 5: fill pos[0..n-1] := NONE
  obtain ⟨st5, hrun5, h5_cap, h5_cost, h5_wlen, h5_vlen, h5_w, _, h5_va, h5_pos, h5_wa_other⟩ :=
    run_fill_loop (st := st4) (arr := "pos") (boundVar := "n") (valVar := "NONE")
      (by decide) (by decide)
      (by rw [h4_cap_eq]; exact h1_cap_lt)
      (by rw [h4_n, h4_cap_eq]; exact hn_cap)
      (by rw [h4_n, h4_lpos])
  -- Part 6: fill A[0..maxRankCap-1] := NONE
  have h5_cap_eq : st5.cap = (G.n + G.m + 2) ^ 3 := h5_cap.trans h4_cap_eq
  have h5_maxRankCap : st5.w "maxRankCap" = 2 * Nat.log 2 (G.n + G.m + 1) + 4 :=
    (h5_w "maxRankCap" (by decide)).trans h4_maxRankCap
  have h5_NONE : st5.w "NONE" = G.n + G.m + 1 := (h5_w "NONE" (by decide)).trans h4_NONE
  obtain ⟨st6, hrun6, h6_cap, h6_cost, h6_wlen, h6_vlen, h6_w, _, h6_va, h6_A, h6_wa_other⟩ :=
    run_fill_loop (st := st5) (arr := "A") (boundVar := "maxRankCap") (valVar := "NONE")
      (by decide) (by decide)
      (by rw [h5_cap_eq]; exact h1_cap_lt)
      (by rw [h5_maxRankCap, h5_cap_eq]; exact hrank_cap)
      (by rw [h5_maxRankCap, h5_wlen "A", h4_lA])
  -- Part 7: nextFree := 0; rootsLen := 0; minIdx := NONE
  have h6_cap_eq : st6.cap = (G.n + G.m + 2) ^ 3 := h6_cap.trans h5_cap_eq
  have h6_NONE : st6.w "NONE" = G.n + G.m + 1 := (h6_w "NONE" (by decide)).trans h5_NONE
  obtain ⟨st0, hrun7, h0_cap6, h0_cost6, h0_nextFree, h0_rootsLen, h0_minIdx_val,
    h0_w6, _, h0_wlen6, h0_vlen6, h0_wa6, h0_va6⟩ :=
    run_setup_tail h6_NONE (by rw [h6_cap_eq]; exact h0_cap)
  -- Assemble Runs stmtSetupEmpty
  have hrun_empty : Runs stmtSetupEmpty (initState hollowDijkstraProgram G s) st0 := by
    rw [stmtSetupEmpty, setupEmptyStmts_eq]
    have h12 : Runs (seqList ([stmtBuildAdj] ++ setupDistLogStmts))
        (initState hollowDijkstraProgram G s) st2 :=
      Runs.seqList_append (by simp) (by simp [setupDistLogStmts]) hrun1 hrun2
    have h13 := Runs.seqList_append (ys := [stmtLogLoop]) (by simp) (by simp) h12 hrun3
    have h14a := Runs.seqList_append (by simp) (by simp [setupCapsAlloc1Stmts]) h13 hrun3b
    have h14b := Runs.seqList_append (by simp) (by simp [setupAlloc2Stmts]) h14a hrun4b
    have h15 := Runs.seqList_append (by simp) (by simp [fillLoopStmts]) h14b hrun5
    have h16 := Runs.seqList_append (by simp) (by simp [fillLoopStmts]) h15 hrun6
    exact Runs.seqList_append (by simp) (by simp [setupTailStmts]) h16 hrun7
  -- Helper chain equalities on st0
  have h0_wlen : ∀ a, st0.wlen a = st4.wlen a := fun a =>
    (h0_wlen6 a).trans ((h6_wlen a).trans (h5_wlen a))
  have h0_vlen : ∀ a, st0.vlen a = st4.vlen a := fun a =>
    (h0_vlen6 a).trans ((h6_vlen a).trans (h5_vlen a))
  have h0_wa4 : ∀ a j, a ≠ "A" → a ≠ "pos" → st0.wa a j = st4.wa a j := fun a j haA hap =>
    (h0_wa6 a j).trans ((h6_wa_other a j haA).trans (h5_wa_other a j hap))
  have h0_va4 : ∀ a j, st0.va a j = st4.va a j := fun a j =>
    (h0_va6 a j).trans ((h6_va a j).trans (h5_va a j))
  have h0_w4 : ∀ r, r ≠ "nextFree" → r ≠ "rootsLen" → r ≠ "minIdx" → r ≠ "i" →
      st0.w r = st4.w r := fun r h1 h2 h3 h4 =>
    (h0_w6 r h1 h2 h3).trans ((h6_w r h4).trans (h5_w r h4))
  have h0_w3 : ∀ r, r ≠ "nextFree" → r ≠ "rootsLen" → r ≠ "minIdx" → r ≠ "i" →
      r ≠ "maxRankCap" → r ≠ "nodeCap" → r ≠ "NONE" → st0.w r = st3.w r :=
    fun r h1 h2 h3 h4 h5 h6 h7 =>
      (h0_w4 r h1 h2 h3 h4).trans ((h4_w r).trans (h3b_w r h5 h6 h7))
  have h0_wlen2 : ∀ a, a ≠ "next" → a ≠ "isRoot" → a ≠ "pos" → a ≠ "roots" → a ≠ "L" → a ≠ "A" →
      a ≠ "item" → a ≠ "rank" → a ≠ "child" → st0.wlen a = st2.wlen a :=
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (h0_wlen a).trans ((h4_wlen a h1 h2 h3 h4 h5 h6).trans
        ((h3b_wlen a h7 h8 h9).trans (h3_wlen a)))
  have h0_wa2 : ∀ a j, a ≠ "next" → a ≠ "isRoot" → a ≠ "pos" → a ≠ "roots" → a ≠ "L" → a ≠ "A" →
      a ≠ "item" → a ≠ "rank" → a ≠ "child" → st0.wa a j = st2.wa a j :=
    fun a j h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (h0_wa4 a j h6 h3).trans ((h4_wa a j h1 h2 h3 h4 h5 h6).trans
        ((h3b_wa a j h7 h8 h9).trans (h3_wa a j)))
  have h0_wa1 : ∀ a j, a ∈ (["src", "dst", "head", "enext"] : List String) →
      st0.wa a j = st1.wa a j := by
    intro a j ha
    rcases (by simpa using ha : a = "src" ∨ a = "dst" ∨ a = "head" ∨ a = "enext") with
      rfl | rfl | rfl | rfl
    · exact (h0_wa2 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans (h2_wa _ _ (by decide) (by decide))
    · exact (h0_wa2 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans (h2_wa _ _ (by decide) (by decide))
    · exact (h0_wa2 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans (h2_wa _ _ (by decide) (by decide))
    · exact (h0_wa2 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans (h2_wa _ _ (by decide) (by decide))
  have gm0 : GraphMem G st0 := {
    n_pos := hn
    w_n := (h0_w4 "n" (by decide) (by decide) (by decide) (by decide)).trans h4_n
    w_m := (h0_w3 "m" (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h3_m
    w_logNM := (h0_w3 "logNM" (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h3_logNM
    w_maxRankCap := (h0_w4 "maxRankCap" (by decide) (by decide) (by decide) (by decide)).trans h4_maxRankCap
    w_nodeCap := (h0_w4 "nodeCap" (by decide) (by decide) (by decide) (by decide)).trans
      ((h4_w "nodeCap").trans h3b_nodeCap)
    w_NONE := (h0_w4 "NONE" (by decide) (by decide) (by decide) (by decide)).trans h4_NONE
    cap_eq := h0_cap6.trans h6_cap_eq
    len_src := (h0_wlen2 "src" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ((h2_wlen "src" (by decide) (by decide)).trans h1_lsrc)
    len_dst := (h0_wlen2 "dst" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ((h2_wlen "dst" (by decide) (by decide)).trans h1_ldst)
    len_w := (h0_vlen "w").trans ((h4_vlen "w").trans ((h3b_vlen "w" (by decide)).trans
      ((h3_vlen "w").trans ((h2_vlen "w" (by decide)).trans h1_lw))))
    len_head := (h0_wlen2 "head" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ((h2_wlen "head" (by decide) (by decide)).trans h1_lhead)
    len_enext := (h0_wlen2 "enext" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans ((h2_wlen "enext" (by decide) (by decide)).trans h1_lenext)
    len_reach := (h0_wlen2 "reach" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h2_lreach
    len_settled := (h0_wlen2 "settled" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h2_lsettled
    len_dist := (h0_vlen "dist").trans ((h4_vlen "dist").trans ((h3b_vlen "dist" (by decide)).trans
      ((h3_vlen "dist").trans h2_ldist)))
    len_item := (h0_wlen "item").trans
      ((h4_wlen "item" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3b_litem)
    len_key := (h0_vlen "key").trans ((h4_vlen "key").trans h3b_lkey)
    len_rank := (h0_wlen "rank").trans
      ((h4_wlen "rank" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3b_lrank)
    len_child := (h0_wlen "child").trans
      ((h4_wlen "child" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3b_lchild)
    len_next := (h0_wlen "next").trans h4_lnext
    len_isRoot := (h0_wlen "isRoot").trans h4_lisRoot
    len_pos := (h0_wlen "pos").trans h4_lpos
    len_roots := (h0_wlen "roots").trans h4_lroots
    len_L := (h0_wlen "L").trans h4_lL
    len_A := (h0_wlen "A").trans h4_lA
    src_eq := fun e => (h0_wa1 "src" e.val (by simp)).trans (h1_src e)
    dst_eq := fun e => (h0_wa1 "dst" e.val (by simp)).trans (h1_dst e)
    w_eq := fun e => (h0_va4 "w" e.val).trans ((h4_va "w" e.val).trans
      ((h3b_va "w" e.val (by decide)).trans ((h3_va "w" e.val).trans
        ((h2_va "w" e.val (by decide)).trans (h1_w e)))))
    adj_rep := fun u => by
      rw [h0_wa1 "head" u.val (by simp)]
      exact (h1_adj u).congr_enext (fun e _ => h0_wa1 "enext" e.val (by simp))
  }
  have h0_reach : ∀ v : Fin G.n, st0.wa "reach" v.val = 0 := fun v =>
    (h0_wa2 "reach" v.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (h2_reach0 v.val)
  have h0_settled : ∀ v : Fin G.n, st0.wa "settled" v.val = 0 := fun v =>
    (h0_wa2 "settled" v.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (h2_settled0 v.val)
  have h0_pos : ∀ v : Fin G.n, st0.wa "pos" v.val = st0.w "NONE" := fun v =>
    (h0_wa6 "pos" v.val).trans ((h6_wa_other "pos" v.val (by decide)).trans
      ((h5_pos v.val (by rw [h4_n]; exact v.isLt)).trans (h4_NONE.trans gm0.w_NONE.symm)))
  have h0_A : ∀ i < st0.w "maxRankCap", st0.wa "A" i = st0.w "NONE" := by
    intro i hi
    rw [gm0.w_maxRankCap] at hi
    exact (h0_wa6 "A" i).trans
      ((h6_A i (by rw [h5_maxRankCap]; exact hi)).trans (h5_NONE.trans gm0.w_NONE.symm))
  have h0_minIdx : st0.w "minIdx" = st0.w "NONE" := h0_minIdx_val.trans gm0.w_NONE.symm
  have h0_s : st0.w "s" = s.val :=
    (h0_w3 "s" (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h3_s
  have heap0 : HeapInv G st0 [] := {
    nextFree_le := by rw [h0_nextFree]; exact Nat.zero_le _
    rootsLen_eq := h0_rootsLen
    roots_eq := fun _ hi => by simp at hi
    trees_valid := by simp
    roots_full := by simp
    nodup := by simp [forestNodes]
    A_empty := h0_A
    node_item := by simp [forestNodes]
    elig_pos := fun v hv => (hv.1 (h0_reach v)).elim
    not_elig_pos := fun v _ => h0_pos v
    min_spec := Or.inl ⟨rfl, h0_minIdx⟩
  }
  -- Part 8: 4 pre-insert statements leading from st0 to st_pre
  obtain ⟨st_pre, hrun_pre, hpre_cap, hpre_cost, hpre_wlen, hpre_vlen,
    hpre_vins, hpre_w_other, hpre_kins, hpre_v_other,
    hpre_reach_s, hpre_wa_other, hpre_dist_s, hpre_va_other⟩ :=
    run_setup_pre_insert h0_s (by rw [gm0.cap_eq]; exact h1_cap_lt)
      (by rw [gm0.len_reach]; exact s.isLt) (by rw [gm0.len_dist]; exact s.isLt)
  have hcompose : ∀ st_final, Runs Code.stmtInsert st_pre st_final →
      Runs Code.stmtSetup (initState hollowDijkstraProgram G s) st_final := by
    intro st_final hins
    rw [stmtSetup_eq]
    have hpre_full : Runs (seqList (setupEmptyStmts ++ setupPreInsertStmts))
        (initState hollowDijkstraProgram G s) st_pre :=
      Runs.seqList_append (by simp [setupEmptyStmts]) (by simp [setupPreInsertStmts])
        hrun_empty hrun_pre
    exact Runs.seqList_append
      (xs := setupEmptyStmts ++ setupPreInsertStmts) (ys := [Code.stmtInsert])
      (by simp [setupEmptyStmts]) (by simp) hpre_full hins
  have gm_pre : GraphMem G st_pre :=
    gm0.frame hpre_cap
      (fun r hr => hpre_w_other r (by intro h; subst h; simp at hr))
      hpre_wlen hpre_vlen
      (fun a ha i => hpre_wa_other a i (Or.inl (by intro h; subst h; simp at ha)))
      (fun i => hpre_va_other "w" i (Or.inl (by decide)))
  have hmemLabels : memLabels G st_pre = initLabels s := by
    funext v
    simp only [memLabels, State.label, initLabels]
    by_cases hvs : v = s
    · subst hvs
      simp [hpre_reach_s, hpre_dist_s]
    · have hne : v.val ≠ s.val := fun h => hvs (Fin.ext h)
      have hr0 : st_pre.wa "reach" v.val = 0 :=
        (hpre_wa_other "reach" v.val (Or.inr hne)).trans (h0_reach v)
      simp [hvs, hr0]
  have hcost_le : st_pre.cost ≤ 30 * (G.n + G.m + 1) + 20 * (Nat.log 2 (G.n + G.m + 1) + 1) := by
    rw [hpre_cost, h0_cost6, h6_cost, h5_maxRankCap, h5_cost, h4_n, h4_cost, h3b_cost, h3_cost,
      h2_cost, h1_cost]
    exact setup_cost_arith hn
  exact ⟨st0, st_pre, {
    runs_empty := hrun_empty
    compose := hcompose
    gm0 := gm0
    gm_pre := gm_pre
    heap0 := heap0
    nextFree0 := h0_nextFree
    reach0 := h0_reach
    settled0 := h0_settled
    settled_pre := fun v => (hpre_wa_other "settled" v.val (Or.inl (by decide))).trans (h0_settled v)
    memLabels_pre := hmemLabels
    pre_cap := hpre_cap
    pre_wlen := hpre_wlen
    pre_vlen := hpre_vlen
    pre_w_vins := hpre_vins
    pre_w_other := hpre_w_other
    pre_v_kins := hpre_kins
    pre_v_other := hpre_v_other
    pre_wa_reach_s := hpre_reach_s
    pre_wa_other := hpre_wa_other
    pre_va_dist_s := hpre_dist_s
    pre_va_other := hpre_va_other
    pre_cost := hpre_cost
    cost_pre_le := hcost_le
  }⟩

end HollowSSSP
