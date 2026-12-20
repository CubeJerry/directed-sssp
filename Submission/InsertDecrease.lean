import Submission.HeapState

/-!
Symbolic execution and Hollow Heap invariant preservation for `stmtInsert` and `stmtDecreaseKey`.

This module proves:
- `HeapUpdateFrame`: frame predicate preserving all static, graph, and Dijkstra loop registers/arrays.
- `run_insert`: `stmtInsert` runs in ≤ 18 steps, appends a rank-0 full root `[.node nextFree []]`,
  preserves `GraphMem`, `HeapInv`, `forestHollowDeg`, and `HeapUpdateFrame`.
- `run_decreaseKey`: `stmtDecreaseKey` runs in ≤ 26 steps, updates roots in-place or hollows
  non-root nodes (splitting off children of rank `< r - 2` when `3 ≤ rank`), preserves
  `GraphMem`, `HeapInv`, `HeapUpdateFrame`, and increases `F.length + forestHollowDeg` by at most 3.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped NNReal Code

/-- Frame preserved by both `stmtInsert` and `stmtDecreaseKey`. -/
structure HeapUpdateFrame (s t : Memory) : Prop where
  cap_eq : t.cap = s.cap
  wlen_eq : ∀ a, t.wlen a = s.wlen a
  vlen_eq : ∀ a, t.vlen a = s.vlen a
  w_static : ∀ r ∈ (["n", "m", "logNM", "maxRankCap", "nodeCap", "NONE", "u_min", "e", "v_dst"] : List String),
    t.w r = s.w r
  v_static : ∀ r ∈ (["du", "cand_d"] : List String), t.v r = s.v r
  wa_static : ∀ a ∈ (["src", "dst", "head", "enext", "reach", "settled"] : List String), ∀ i,
    t.wa a i = s.wa a i
  va_static : ∀ a ∈ (["w", "dist"] : List String), ∀ i, t.va a i = s.va a i

theorem HeapUpdateFrame.graphMem {G : Graph} {s t : Memory}
    (gm : GraphMem G s) (hf : HeapUpdateFrame s t) : GraphMem G t :=
  gm.frame hf.cap_eq
    (fun r hr => hf.w_static r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
    hf.wlen_eq hf.vlen_eq
    (fun a ha => hf.wa_static a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto))
    (hf.va_static "w" (by simp))

/-! ### Symbolic execution of `Code.stmtInsert` -/

private theorem exec_stmtInsert {st : Memory}
    (hcap3 : 3 < st.cap)
    (hu_cap : st.w "nextFree" + 1 < st.cap)
    (hrl_cap : st.w "rootsLen" + 1 < st.cap)
    (hu_item : st.w "nextFree" < st.wlen "item")
    (hu_key : st.w "nextFree" < st.vlen "key")
    (hu_rank : st.w "nextFree" < st.wlen "rank")
    (hu_child : st.w "nextFree" < st.wlen "child")
    (hu_next : st.w "nextFree" < st.wlen "next")
    (hu_isRoot : st.w "nextFree" < st.wlen "isRoot")
    (hv_pos : st.w "v_ins" < st.wlen "pos")
    (hrl_roots : st.w "rootsLen" < st.wlen "roots")
    (hmin_key : st.w "minIdx" ≠ st.w "NONE" → st.w "minIdx" < st.vlen "key")
    (hmin_ne_u : st.w "minIdx" ≠ st.w "NONE" → st.w "minIdx" ≠ st.w "nextFree") :
    ∃ st' : Memory,
      Runs Code.stmtInsert st st' ∧
      st'.cost ≤ st.cost + 18 ∧
      HeapUpdateFrame st st' ∧
      st'.w "nextFree" = st.w "nextFree" + 1 ∧
      st'.w "rootsLen" = st.w "rootsLen" + 1 ∧
      st'.w "minIdx" = (if st.w "minIdx" = st.w "NONE" then st.w "nextFree"
                        else if st.v "k_ins" ≤ st.va "key" (st.w "minIdx") then st.w "nextFree"
                        else st.w "minIdx") ∧
      (∀ i, st'.wa "item" i = if i = st.w "nextFree" then st.w "v_ins" else st.wa "item" i) ∧
      (∀ i, st'.va "key" i = if i = st.w "nextFree" then st.v "k_ins" else st.va "key" i) ∧
      (∀ i, st'.wa "rank" i = if i = st.w "nextFree" then 0 else st.wa "rank" i) ∧
      (∀ i, st'.wa "child" i = if i = st.w "nextFree" then st.w "NONE" else st.wa "child" i) ∧
      (∀ i, st'.wa "next" i = if i = st.w "nextFree" then st.w "NONE" else st.wa "next" i) ∧
      (∀ i, st'.wa "isRoot" i = if i = st.w "nextFree" then 1 else st.wa "isRoot" i) ∧
      (∀ i, st'.wa "pos" i = if i = st.w "v_ins" then st.w "nextFree" else st.wa "pos" i) ∧
      (∀ i, st'.wa "roots" i = if i = st.w "rootsLen" then st.w "nextFree" else st.wa "roots" i) ∧
      (∀ i, st'.wa "A" i = st.wa "A" i) := by
  have hcap0 : 0 < st.cap := by omega
  have hcap1 : 1 < st.cap := by omega
  let u := st.w "nextFree"
  let v := st.w "v_ins"
  let k := st.v "k_ins"
  let rl := st.w "rootsLen"
  let noneVal := st.w "NONE"
  let min0 := st.w "minIdx"
  let s1 := (st.setW "u_new" u).charge 1
  let s2 := (s1.setW "nextFree" (u + 1)).charge 1
  let s3 := (s2.storeW "item" u v).charge 1
  let s4 := (s3.storeV "key" u k).charge 1
  let s5 := (s4.storeW "rank" u 0).charge 1
  let s6 := (s5.storeW "child" u noneVal).charge 1
  let s7 := (s6.storeW "next" u noneVal).charge 1
  let s8 := (s7.storeW "isRoot" u 1).charge 1
  let s9 := (s8.storeW "pos" v u).charge 1
  let s10 := (s9.storeW "roots" rl u).charge 1
  let s11 := (s10.setW "rootsLen" (rl + 1)).charge 1
  have h1 : Runs (.wset "u_new" (Code.wv "nextFree")) st s1 :=
    Runs.wset rfl
  have h2 : Runs (.wset "nextFree" (Code.wv "nextFree" +ʷ Code.wl 1)) s1 s2 :=
    Runs.wset (evalW_add (evalW_var s1 "nextFree") (evalW_lit hcap1) hu_cap)
  have h3 : Runs (.wstore "item" (Code.wv "u_new") (Code.wv "v_ins")) s2 s3 :=
    Runs.wstore (evalW_var s2 "u_new") (evalW_var s2 "v_ins") hu_item
  have h4 : Runs (.vstore "key" (Code.wv "u_new") (Code.vv "k_ins")) s3 s4 :=
    Runs.vstore (evalW_var s3 "u_new") (evalV_var s3 "k_ins") hu_key
  have h5 : Runs (.wstore "rank" (Code.wv "u_new") (Code.wl 0)) s4 s5 :=
    Runs.wstore (evalW_var s4 "u_new") (evalW_lit hcap0) hu_rank
  have h6 : Runs (.wstore "child" (Code.wv "u_new") (Code.wv "NONE")) s5 s6 :=
    Runs.wstore (evalW_var s5 "u_new") (evalW_var s5 "NONE") hu_child
  have h7 : Runs (.wstore "next" (Code.wv "u_new") (Code.wv "NONE")) s6 s7 :=
    Runs.wstore (evalW_var s6 "u_new") (evalW_var s6 "NONE") hu_next
  have h8 : Runs (.wstore "isRoot" (Code.wv "u_new") (Code.wl 1)) s7 s8 :=
    Runs.wstore (evalW_var s7 "u_new") (evalW_lit hcap1) hu_isRoot
  have h9 : Runs (.wstore "pos" (Code.wv "v_ins") (Code.wv "u_new")) s8 s9 :=
    Runs.wstore (evalW_var s8 "v_ins") (evalW_var s8 "u_new") hv_pos
  have h10 : Runs (.wstore "roots" (Code.wv "rootsLen") (Code.wv "u_new")) s9 s10 :=
    Runs.wstore (evalW_var s9 "rootsLen") (evalW_var s9 "u_new") hrl_roots
  have h11 : Runs (.wset "rootsLen" (Code.wv "rootsLen" +ʷ Code.wl 1)) s10 s11 :=
    Runs.wset (evalW_add (evalW_var s10 "rootsLen") (evalW_lit hcap1) hrl_cap)
  have htest_eq : evalW s11 (Code.wv "minIdx" =ʷ Code.wv "NONE") =
      some (if min0 = noneVal then 1 else 0) :=
    evalW_eq (evalW_var s11 "minIdx") (evalW_var s11 "NONE") hcap1
  by_cases hmin_eq : min0 = noneVal
  · let s12 := s11.charge 1
    let s13 := (s12.setW "minIdx" u).charge 1
    have hbranch : Runs (.ite (Code.wv "minIdx" =ʷ Code.wv "NONE")
        (.wset "minIdx" (Code.wv "u_new"))
        (Code.seqList [.vle "cmp" (Code.vv "k_ins") (Code.vld "key" (Code.wv "minIdx")),
          .ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_new")) .skip])) s11 s13 := by
      refine Runs.ite_true (k := 1) (by simpa [hmin_eq] using htest_eq) (by decide) ?_
      exact Runs.wset (evalW_var s12 "u_new")
    have hrun : Runs Code.stmtInsert st s13 :=
      Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 (Runs.seq h5
        (Runs.seq h6 (Runs.seq h7 (Runs.seq h8 (Runs.seq h9 (Runs.seq h10
          (Runs.seq h11 hbranch))))))))))
    refine ⟨s13, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s13, s12, s11, State.charge, State.setW, hmin_eq, min0, noneVal, u]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, v]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, k]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, v]
    · intro i; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u, rl]
    · intro i; rfl
  · have hmin_klen : min0 < st.vlen "key" := hmin_key hmin_eq
    have hmin_ne : min0 ≠ u := hmin_ne_u hmin_eq
    let s12 := s11.charge 1
    have hs12_key : s12.va "key" min0 = st.va "key" min0 := by
      simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, hmin_ne]
    let cmpBit : ℕ := if k ≤ st.va "key" min0 then 1 else 0
    let s13 := (s12.setW "cmp" cmpBit).charge 1
    have h13 : Runs (.vle "cmp" (Code.vv "k_ins") (Code.vld "key" (Code.wv "minIdx"))) s12 s13 := by
      have hv_load : evalV realOps s12 (Code.vld "key" (Code.wv "minIdx")) = some (st.va "key" min0) := by
        rw [← hs12_key]
        exact evalV_load (evalW_var s12 "minIdx") hmin_klen
      exact Runs.vle (evalV_var s12 "k_ins") hv_load hcap1
    let s14 := s13.charge 1
    by_cases hkle : k ≤ st.va "key" min0
    · let s15 := (s14.setW "minIdx" u).charge 1
      have h14 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_new")) .skip) s13 s15 := by
        refine Runs.ite_true (k := 1) (by simp [s13, cmpBit, hkle, Code.wv, State.charge, State.setW]) (by decide) ?_
        exact Runs.wset (evalW_var s14 "u_new")
      have hbranch : Runs (.ite (Code.wv "minIdx" =ʷ Code.wv "NONE")
          (.wset "minIdx" (Code.wv "u_new"))
          (Code.seqList [.vle "cmp" (Code.vv "k_ins") (Code.vld "key" (Code.wv "minIdx")),
            .ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_new")) .skip])) s11 s15 :=
        Runs.ite_false (by simpa [hmin_eq] using htest_eq) (Runs.seq h13 h14)
      have hrun : Runs Code.stmtInsert st s15 :=
        Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 (Runs.seq h5
          (Runs.seq h6 (Runs.seq h7 (Runs.seq h8 (Runs.seq h9 (Runs.seq h10
            (Runs.seq h11 hbranch))))))))))
      refine ⟨s15, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV]; omega
      · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl
        · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl
      · simp [s15, State.charge, State.setW, hmin_eq, hkle, min0, noneVal, u, k]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, v]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, k]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, v]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, rl]
      · intro i; rfl
    · let s15 := s14.charge 1
      have h14 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_new")) .skip) s13 s15 :=
        Runs.ite_false (by simp [s13, cmpBit, hkle, Code.wv, State.charge, State.setW]) (Runs.skip s14)
      have hbranch : Runs (.ite (Code.wv "minIdx" =ʷ Code.wv "NONE")
          (.wset "minIdx" (Code.wv "u_new"))
          (Code.seqList [.vle "cmp" (Code.vv "k_ins") (Code.vld "key" (Code.wv "minIdx")),
            .ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_new")) .skip])) s11 s15 :=
        Runs.ite_false (by simpa [hmin_eq] using htest_eq) (Runs.seq h13 h14)
      have hrun : Runs Code.stmtInsert st s15 :=
        Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 (Runs.seq h5
          (Runs.seq h6 (Runs.seq h7 (Runs.seq h8 (Runs.seq h9 (Runs.seq h10
            (Runs.seq h11 hbranch))))))))))
      refine ⟨s15, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV]; omega
      · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> rfl
        · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl
      · simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, hmin_eq, hkle, min0, noneVal, k]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, v]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, k]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, noneVal]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, v]
      · intro i; simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          State.charge, State.setW, State.storeW, State.storeV, u, rl]
      · intro i; rfl

/-! ### Main Theorem 1: `run_insert` -/

theorem run_insert {G : Graph} {st0 st : Memory} {F : List HTree} {v : Fin G.n} {k : ℝ≥0}
    (gm : GraphMem G st)
    (hi0 : HeapInv G st0 F)
    (hw_agree : ∀ r ∈ (["maxRankCap", "NONE", "nextFree", "rootsLen", "minIdx"] : List String),
      st.w r = st0.w r)
    (hwa_agree : ∀ a ∈ (["item", "rank", "child", "next", "isRoot", "pos", "roots", "A", "settled"] : List String),
      ∀ i, st.wa a i = st0.wa a i)
    (hkey_agree : ∀ i, st.va "key" i = st0.va "key" i)
    (hother : ∀ u : Fin G.n, u ≠ v →
      st.wa "reach" u.val = st0.wa "reach" u.val ∧ st.va "dist" u.val = st0.va "dist" u.val)
    (hv_unreach : st0.wa "reach" v.val = 0)
    (hv_unset : st0.wa "settled" v.val = 0)
    (hv_reach : st.wa "reach" v.val = 1)
    (hv_dist : st.va "dist" v.val = k)
    (hv_ins : st.w "v_ins" = v.val)
    (hk_ins : st.v "k_ins" = k)
    (hnf : st.w "nextFree" < G.n + G.m) :
    ∃ st' : Memory,
      Runs Code.stmtInsert st st' ∧
      GraphMem G st' ∧
      HeapInv G st' (F ++ [.node (st.w "nextFree") []]) ∧
      st'.w "nextFree" = st.w "nextFree" + 1 ∧
      forestHollowDeg st' (F ++ [.node (st.w "nextFree") []]) = forestHollowDeg st0 F ∧
      st'.cost ≤ st.cost + 18 ∧
      HeapUpdateFrame st st' := by
  have hcap := gm.cap_bounds
  have hnf_eq : st.w "nextFree" = st0.w "nextFree" := hw_agree "nextFree" (by simp)
  have hnone_eq : st.w "NONE" = st0.w "NONE" := hw_agree "NONE" (by simp)
  have hrl_eq : st.w "rootsLen" = st0.w "rootsLen" := hw_agree "rootsLen" (by simp)
  have hmin_eq : st.w "minIdx" = st0.w "minIdx" := hw_agree "minIdx" (by simp)
  have hmrc_eq : st.w "maxRankCap" = st0.w "maxRankCap" := hw_agree "maxRankCap" (by simp)
  have hrl_le_nf : st.w "rootsLen" ≤ st.w "nextFree" := by
    rw [hrl_eq, hi0.rootsLen_eq, hnf_eq]
    exact hi0.rootsLen_le_nextFree
  have hmin_lt_nf : st.w "minIdx" ≠ st.w "NONE" → st.w "minIdx" < st.w "nextFree" := by
    intro hne
    rw [hmin_eq, hnone_eq] at hne
    rcases hi0.min_spec with ⟨_, hnone⟩ | ⟨t, ht, hroot, _⟩
    · exact (hne hnone).elim
    · rw [hmin_eq, ← hroot, hnf_eq]
      exact (hi0.trees_valid t ht).mem_lt t.root_mem_nodes
  obtain ⟨st', hrun, hcost, hframe, hnf', hrl', hmin',
      hitem', hkey', hrank', hchild', hnext', hisRoot', hpos', hroots', hA'⟩ :=
    exec_stmtInsert hcap.1 (by omega) (by omega)
      (by rw [gm.len_item]; omega) (by rw [gm.len_key]; omega)
      (by rw [gm.len_rank]; omega) (by rw [gm.len_child]; omega)
      (by rw [gm.len_next]; omega) (by rw [gm.len_isRoot]; omega)
      (by rw [hv_ins, gm.len_pos]; exact v.isLt)
      (by rw [gm.len_roots]; omega)
      (fun hne => by have := hmin_lt_nf hne; rw [gm.len_key]; omega)
      (fun hne => Nat.ne_of_lt (hmin_lt_nf hne))
  have gm' : GraphMem G st' := hframe.graphMem gm
  have hnone' : st'.w "NONE" = st0.w "NONE" := (hframe.w_static "NONE" (by simp)).trans hnone_eq
  have hmrc' : st'.w "maxRankCap" = st0.w "maxRankCap" :=
    (hframe.w_static "maxRankCap" (by simp)).trans hmrc_eq
  let u := st.w "nextFree"
  have hu_eq : u = st0.w "nextFree" := hnf_eq
  have hfn_lt : ∀ x ∈ forestNodes F, x < u := fun x hx => hu_eq ▸ hi0.forestNodes_lt hx
  have hfn_ne : ∀ x ∈ forestNodes F, x ≠ u := fun x hx => Nat.ne_of_lt (hfn_lt x hx)
  have hv_ne_none : v.val ≠ st'.w "NONE" := by
    rw [gm'.w_NONE]; have := v.isLt; omega
  have hv_elig' : Eligible G st' v := by
    refine ⟨?_, ?_⟩
    · rw [hframe.wa_static "reach" (by simp) v.val, hv_reach]; decide
    · rw [hframe.wa_static "settled" (by simp) v.val, hwa_agree "settled" (by simp) v.val, hv_unset]
  have helig_other : ∀ w : Fin G.n, w ≠ v → (Eligible G st' w ↔ Eligible G st0 w) := by
    intro w hw
    simp only [Eligible, hframe.wa_static "reach" (by simp) w.val,
      hframe.wa_static "settled" (by simp) w.val, (hother w hw).1,
      hwa_agree "settled" (by simp) w.val]
  have hvalid_old : ∀ t ∈ F, HTree.Valid st' true t := by
    intro t ht
    have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht
    have hne_u : ∀ x ∈ t.nodes, x ≠ u := fun x hx =>
      hfn_ne x (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
    exact (hi0.trees_valid t ht).congr hnd_t hnone' (by rw [hnf', hnf_eq]; omega)
      (fun x hx => by rw [hisRoot', ite_eq_right (hne_u x hx), hwa_agree "isRoot" (by simp)])
      (fun x hx => by rw [hitem', ite_eq_right (hne_u x hx), hwa_agree "item" (by simp)])
      (fun x hx => by rw [hkey', ite_eq_right (hne_u x hx), hkey_agree])
      (fun x hx => by rw [hrank', ite_eq_right (hne_u x hx), hwa_agree "rank" (by simp)])
      (fun x hx => by rw [hchild', ite_eq_right (hne_u x hx), hwa_agree "child" (by simp)])
      (fun x hx _ => by rw [hnext', ite_eq_right (hne_u x hx), hwa_agree "next" (by simp)])
  have hvalid_new : HTree.Valid st' true (.node u []) := by
    simp only [HTree.Valid]
    refine ⟨by rw [hnf']; omega, by rw [hisRoot', ite_eq_left rfl]; rfl, ?_,
      fun _ hc => by simp at hc, ?_, fun _ hc => by simp at hc⟩
    · simp only [List.map_nil, HTree.ChildListRep]
      rw [hchild', ite_eq_left rfl, hframe.w_static "NONE" (by simp)]
    · have hitem_u : st'.wa "item" u = v.val := by rw [hitem', ite_eq_left rfl, hv_ins]
      have hrank_u : st'.wa "rank" u = 0 := by rw [hrank', ite_eq_left rfl]
      rw [hitem_u, ite_eq_left hv_ne_none, hrank_u]
      simp
  have hhi' : HeapInv G st' (F ++ [.node u []]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnf']; omega
    · rw [hrl', hrl_eq, hi0.rootsLen_eq]; simp
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < F.length
      · have hne_rl : i ≠ st.w "rootsLen" := by rw [hrl_eq, hi0.rootsLen_eq]; omega
        rw [hroots', ite_eq_right hne_rl, hwa_agree "roots" (by simp), hi0.roots_eq i hlt,
          List.getElem_append_left hlt]
      · have hi_eq : i = F.length := by omega
        subst hi_eq
        have heq_rl : F.length = st.w "rootsLen" := by rw [hrl_eq, hi0.rootsLen_eq]
        rw [hroots', ite_eq_left heq_rl, List.getElem_append_right le_rfl]
        simp [u]
    · intro t ht
      rcases List.mem_append.mp ht with htF | htnew
      · exact hvalid_old t htF
      · simp only [List.mem_singleton] at htnew
        subst htnew
        exact hvalid_new
    · intro t ht
      rcases List.mem_append.mp ht with htF | htnew
      · have hne : t.root ≠ u := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, htF, t.root_mem_nodes⟩)
        rw [hitem', ite_eq_right hne, hwa_agree "item" (by simp), hnone']
        exact hi0.roots_full t htF
      · simp only [List.mem_singleton] at htnew
        subst htnew
        rw [HTree.root_node, hitem', ite_eq_left rfl, hv_ins]
        exact hv_ne_none
    · have hflat : forestNodes (F ++ [.node u []]) = forestNodes F ++ [u] := by
        simp [forestNodes, HTree.nodes]
      rw [hflat, List.nodup_append]
      exact ⟨hi0.nodup, List.nodup_singleton u, fun x hx y hy heq => by
        simp only [List.mem_singleton] at hy; subst hy; exact hfn_ne x hx heq⟩
    · intro i hi
      rw [hA', hwa_agree "A" (by simp), hnone']
      exact hi0.A_empty i (hmrc' ▸ hi)
    · intro x hx
      have hx' : x ∈ forestNodes F ∨ x = u := by
        simpa [forestNodes, HTree.nodes] using hx
      rcases hx' with hxF | rfl
      · have hne : x ≠ u := hfn_ne x hxF
        rw [hitem', ite_eq_right hne, hwa_agree "item" (by simp), hnone']
        rcases hi0.node_item x hxF with hhol | ⟨w, hwitem, hwelig, hwpos, hwkey⟩
        · exact Or.inl hhol
        · have hw_ne_v : w ≠ v := by
            intro heq; subst heq; exact hwelig.1 hv_unreach
          refine Or.inr ⟨w, hwitem, (helig_other w hw_ne_v).mpr hwelig, ?_, ?_⟩
          · rw [hpos', ite_eq_right (by rw [hv_ins]; exact fun h => hw_ne_v (Fin.ext h)),
              hwa_agree "pos" (by simp), hwpos]
          · rw [hkey', ite_eq_right hne, hkey_agree, hwkey,
              hframe.va_static "dist" (by simp) w.val, (hother w hw_ne_v).2]
      · refine Or.inr ⟨v, ?_, hv_elig', ?_, ?_⟩
        · rw [hitem', ite_eq_left rfl, hv_ins]
        · rw [hpos', ite_eq_left hv_ins.symm]
        · rw [hkey', ite_eq_left rfl, hk_ins, hframe.va_static "dist" (by simp) v.val, hv_dist]
    · intro w hw
      by_cases hwv : w = v
      · subst hwv
        rw [hpos', ite_eq_left hv_ins.symm, hitem', ite_eq_left rfl, hv_ins]
        exact ⟨by simp [forestNodes, HTree.nodes, u], rfl⟩
      · have hw0 : Eligible G st0 w := (helig_other w hwv).mp hw
        obtain ⟨hpmem, hpitem⟩ := hi0.elig_pos w hw0
        have hp_ne : st0.wa "pos" w.val ≠ u := hfn_ne _ hpmem
        have hpos_eq : st'.wa "pos" w.val = st0.wa "pos" w.val := by
          rw [hpos', ite_eq_right (by rw [hv_ins]; exact fun h => hwv (Fin.ext h)),
            hwa_agree "pos" (by simp)]
        rw [hpos_eq, hitem', ite_eq_right hp_ne, hwa_agree "item" (by simp), hpitem]
        exact ⟨by rw [forestNodes, List.flatMap_append]; exact List.mem_append_left _ hpmem, rfl⟩
    · intro w hw
      have hwv : w ≠ v := fun heq => hw (heq ▸ hv_elig')
      have hw0 : ¬ Eligible G st0 w := fun h => hw ((helig_other w hwv).mpr h)
      rw [hpos', ite_eq_right (by rw [hv_ins]; exact fun h => hwv (Fin.ext h)),
        hwa_agree "pos" (by simp), hnone']
      exact hi0.not_elig_pos w hw0
    · refine Or.inr ?_
      by_cases hmin_none : st.w "minIdx" = st.w "NONE"
      · have hF_nil : F = [] := by
          rcases hi0.min_spec with ⟨hF, _⟩ | ⟨t, ht, hroot, _⟩
          · exact hF
          · have hlt : t.root < st0.w "nextFree" := (hi0.trees_valid t ht).mem_lt t.root_mem_nodes
            have h1 : st.w "minIdx" = t.root := hmin_eq.trans hroot.symm
            rw [h1, gm.w_NONE] at hmin_none
            have := hi0.nextFree_le
            omega
        subst hF_nil
        refine ⟨.node u [], by simp, ?_, ?_⟩
        · rw [HTree.root_node, hmin', ite_eq_left hmin_none]
        · intro t' ht'; simp only [List.nil_append, List.mem_singleton] at ht'
          subst ht'; exact le_rfl
      · have hmin0_ne : st0.w "minIdx" ≠ st0.w "NONE" := by
          rw [← hmin_eq, ← hnone_eq]; exact hmin_none
        rcases hi0.min_spec with ⟨_, hnone⟩ | ⟨tmin, htmin, hroot_min, hmin_all⟩
        · exact (hmin0_ne hnone).elim
        · have hkey_F : ∀ t ∈ F, st'.va "key" t.root = st0.va "key" t.root := by
            intro t ht
            have hne : t.root ≠ u := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, ht, t.root_mem_nodes⟩)
            rw [hkey', ite_eq_right hne, hkey_agree]
          have hkey_min_eq : st.va "key" (st.w "minIdx") = st0.va "key" tmin.root := by
            rw [hkey_agree, hmin_eq, hroot_min]
          by_cases hkle : st.v "k_ins" ≤ st.va "key" (st.w "minIdx")
          · refine ⟨.node u [], by simp, ?_, ?_⟩
            · rw [HTree.root_node, hmin', ite_eq_right hmin_none, ite_eq_left hkle]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'F | ht'new
              · rw [HTree.root_node, hkey', ite_eq_left rfl, hkey_F t' ht'F]
                rw [hkey_min_eq] at hkle
                exact hkle.trans (hmin_all t' ht'F)
              · simp only [List.mem_singleton] at ht'new; subst ht'new; exact le_rfl
          · refine ⟨tmin, List.mem_append_left _ htmin, ?_, ?_⟩
            · rw [hmin', ite_eq_right hmin_none, ite_eq_right hkle, hmin_eq, hroot_min]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'F | ht'new
              · rw [hkey_F tmin htmin, hkey_F t' ht'F]
                exact hmin_all t' ht'F
              · simp only [List.mem_singleton] at ht'new; subst ht'new
                rw [HTree.root_node, hkey_F tmin htmin, hkey', ite_eq_left rfl]
                rw [hkey_min_eq] at hkle
                exact le_of_not_ge hkle
  have hdeg : forestHollowDeg st' (F ++ [.node u []]) = forestHollowDeg st0 F := by
    simp only [forestHollowDeg, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hdeg_new : HTree.hollowDeg st' (.node u []) = 0 := by
      simp only [HTree.hollowDeg, List.map_nil, List.sum_nil, add_zero]
      have hitem_u : st'.wa "item" u = v.val := by rw [hitem', ite_eq_left rfl, hv_ins]
      rw [hitem_u, ite_eq_right hv_ne_none]
    have hdeg_F : F.map (HTree.hollowDeg st') = F.map (HTree.hollowDeg st0) := by
      refine List.map_congr_left fun t ht => HTree.hollowDeg_congr hnone' fun x hx => ?_
      have hne : x ≠ u := hfn_ne x (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
      rw [hitem', ite_eq_right hne, hwa_agree "item" (by simp)]
    rw [hdeg_F, hdeg_new, add_zero]
  exact ⟨st', hrun, gm', hhi', hnf', hdeg, hcost, hframe⟩

/-! ### Symbolic execution of `Code.stmtDecreaseKey` -/

private theorem exec_stmtDecreaseKey_root {st : Memory}
    (hcap1 : 1 < st.cap)
    (hv_pos : st.w "v_dec" < st.wlen "pos")
    (hu_isRoot : st.wa "pos" (st.w "v_dec") < st.wlen "isRoot")
    (hu_key : st.wa "pos" (st.w "v_dec") < st.vlen "key")
    (hmin_key : st.w "minIdx" < st.vlen "key")
    (hisRoot : st.wa "isRoot" (st.wa "pos" (st.w "v_dec")) ≠ 0) :
    ∃ st' : Memory,
      Runs Code.stmtDecreaseKey st st' ∧
      st'.cost ≤ st.cost + 26 ∧
      HeapUpdateFrame st st' ∧
      st'.w "nextFree" = st.w "nextFree" ∧
      st'.w "rootsLen" = st.w "rootsLen" ∧
      st'.w "minIdx" = (if st.v "k_dec" ≤
          (if st.w "minIdx" = st.wa "pos" (st.w "v_dec") then st.v "k_dec"
           else st.va "key" (st.w "minIdx"))
        then st.wa "pos" (st.w "v_dec") else st.w "minIdx") ∧
      (∀ a i, st'.wa a i = st.wa a i) ∧
      (∀ i, st'.va "key" i = if i = st.wa "pos" (st.w "v_dec") then st.v "k_dec" else st.va "key" i) := by
  let u_old := st.wa "pos" (st.w "v_dec")
  let k := st.v "k_dec"
  let min0 := st.w "minIdx"
  let s1 := (st.setW "u_old" u_old).charge 1
  have h1 : Runs (.wset "u_old" (Code.wld "pos" (Code.wv "v_dec"))) st s1 :=
    Runs.wset (evalW_load (evalW_var st "v_dec") hv_pos)
  let s2 := s1.charge 1
  let s3 := (s2.storeV "key" u_old k).charge 1
  have h3 : Runs (.vstore "key" (Code.wv "u_old") (Code.vv "k_dec")) s2 s3 :=
    Runs.vstore (evalW_var s2 "u_old") (evalV_var s2 "k_dec") hu_key
  let keyMin : ℝ≥0 := if min0 = u_old then k else st.va "key" min0
  have hs3_key : s3.va "key" min0 = keyMin := by
    simp [s3, s2, s1, keyMin, State.charge, State.setW, State.storeV]
  let cmpBit : ℕ := if k ≤ keyMin then 1 else 0
  let s4 := (s3.setW "cmp" cmpBit).charge 1
  have h4 : Runs (.vle "cmp" (Code.vv "k_dec") (Code.vld "key" (Code.wv "minIdx"))) s3 s4 := by
    have hv_load : evalV realOps s3 (Code.vld "key" (Code.wv "minIdx")) = some keyMin := by
      rw [← hs3_key]
      exact evalV_load (evalW_var s3 "minIdx") hmin_key
    exact Runs.vle (evalV_var s3 "k_dec") hv_load hcap1
  let s5 := s4.charge 1
  have htest : evalW s1 (Code.wld "isRoot" (Code.wv "u_old")) = some (st.wa "isRoot" u_old) :=
    evalW_load (evalW_var s1 "u_old") hu_isRoot
  by_cases hkle : k ≤ keyMin
  · let s6 := (s5.setW "minIdx" u_old).charge 1
    have h5 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_old")) .skip) s4 s6 :=
      Runs.ite_true (k := 1) (by simp [s4, cmpBit, hkle, Code.wv, State.charge, State.setW]) (by decide)
        (Runs.wset (evalW_var s5 "u_old"))
    have hrun : Runs Code.stmtDecreaseKey st s6 :=
      Runs.seq h1 (Runs.ite_true htest hisRoot (Runs.seq h3 (Runs.seq h4 h5)))
    refine ⟨s6, hrun, ?_, ?_, rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
    · simp only [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s6, State.charge, State.setW, hkle, k, keyMin, min0, u_old]
    · intro i; simp [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.storeV, u_old, k]
  · let s6 := s5.charge 1
    have h5 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "u_old")) .skip) s4 s6 :=
      Runs.ite_false (by simp [s4, cmpBit, hkle, Code.wv, State.charge, State.setW]) (Runs.skip s5)
    have hrun : Runs Code.stmtDecreaseKey st s6 :=
      Runs.seq h1 (Runs.ite_true htest hisRoot (Runs.seq h3 (Runs.seq h4 h5)))
    refine ⟨s6, hrun, ?_, ?_, rfl, rfl, ?_, fun _ _ => rfl, ?_⟩
    · simp only [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.storeV, hkle, k, keyMin, min0, u_old]
    · intro i; simp [s6, s5, s4, s3, s2, s1, State.charge, State.setW, State.storeV, u_old, k]

private theorem exec_stmtDecreaseKey_lt_three {st : Memory}
    (hcap3 : 3 < st.cap)
    (hw_cap : st.w "nextFree" + 1 < st.cap)
    (hrl_cap : st.w "rootsLen" + 1 < st.cap)
    (hv_pos : st.w "v_dec" < st.wlen "pos")
    (hu_isRoot : st.wa "pos" (st.w "v_dec") < st.wlen "isRoot")
    (hu_item : st.wa "pos" (st.w "v_dec") < st.wlen "item")
    (hu_rank : st.wa "pos" (st.w "v_dec") < st.wlen "rank")
    (hw_item : st.w "nextFree" < st.wlen "item")
    (hw_key : st.w "nextFree" < st.vlen "key")
    (hw_next : st.w "nextFree" < st.wlen "next")
    (hw_isRoot : st.w "nextFree" < st.wlen "isRoot")
    (hw_rank : st.w "nextFree" < st.wlen "rank")
    (hw_child : st.w "nextFree" < st.wlen "child")
    (hrl_roots : st.w "rootsLen" < st.wlen "roots")
    (hmin_key : st.w "minIdx" < st.vlen "key")
    (hmin_ne_w : st.w "minIdx" ≠ st.w "nextFree")
    (hisRoot : st.wa "isRoot" (st.wa "pos" (st.w "v_dec")) = 0)
    (hru_lt : st.wa "rank" (st.wa "pos" (st.w "v_dec")) < 3) :
    ∃ st' : Memory,
      Runs Code.stmtDecreaseKey st st' ∧
      st'.cost ≤ st.cost + 26 ∧
      HeapUpdateFrame st st' ∧
      st'.w "nextFree" = st.w "nextFree" + 1 ∧
      st'.w "rootsLen" = st.w "rootsLen" + 1 ∧
      st'.w "minIdx" = (if st.v "k_dec" ≤ st.va "key" (st.w "minIdx")
                        then st.w "nextFree" else st.w "minIdx") ∧
      (∀ i, st'.wa "item" i = if i = st.wa "pos" (st.w "v_dec") then st.w "NONE"
                              else if i = st.w "nextFree" then st.w "v_dec" else st.wa "item" i) ∧
      (∀ i, st'.va "key" i = if i = st.w "nextFree" then st.v "k_dec" else st.va "key" i) ∧
      (∀ i, st'.wa "rank" i = if i = st.w "nextFree" then 0 else st.wa "rank" i) ∧
      (∀ i, st'.wa "child" i = if i = st.w "nextFree" then st.w "NONE" else st.wa "child" i) ∧
      (∀ i, st'.wa "next" i = if i = st.w "nextFree" then st.w "NONE" else st.wa "next" i) ∧
      (∀ i, st'.wa "isRoot" i = if i = st.w "nextFree" then 1 else st.wa "isRoot" i) ∧
      (∀ i, st'.wa "pos" i = if i = st.w "v_dec" then st.w "nextFree" else st.wa "pos" i) ∧
      (∀ i, st'.wa "roots" i = if i = st.w "rootsLen" then st.w "nextFree" else st.wa "roots" i) ∧
      (∀ i, st'.wa "A" i = st.wa "A" i) := by
  have hcap0 : 0 < st.cap := by omega
  have hcap1 : 1 < st.cap := by omega
  let v := st.w "v_dec"
  let k := st.v "k_dec"
  let u_old := st.wa "pos" v
  let w := st.w "nextFree"
  let rl := st.w "rootsLen"
  let noneVal := st.w "NONE"
  let min0 := st.w "minIdx"
  let ru := st.wa "rank" u_old
  let s1 := (st.setW "u_old" u_old).charge 1
  let s2 := s1.charge 1
  let s3 := (s2.setW "w_new" w).charge 1
  let s4 := (s3.setW "nextFree" (w + 1)).charge 1
  let s5 := (s4.storeW "item" w v).charge 1
  let s6 := (s5.storeV "key" w k).charge 1
  let s7 := (s6.storeW "next" w noneVal).charge 1
  let s8 := (s7.storeW "isRoot" w 1).charge 1
  let s9 := (s8.storeW "item" u_old noneVal).charge 1
  let s10 := (s9.storeW "pos" v w).charge 1
  let s11 := (s10.setW "ru" ru).charge 1
  let s12 := s11.charge 1
  let s13 := (s12.storeW "rank" w 0).charge 1
  let s14 := (s13.storeW "child" w noneVal).charge 1
  let s15 := (s14.storeW "roots" rl w).charge 1
  let s16 := (s15.setW "rootsLen" (rl + 1)).charge 1
  have h1 : Runs (.wset "u_old" (Code.wld "pos" (Code.wv "v_dec"))) st s1 :=
    Runs.wset (evalW_load (evalW_var st "v_dec") hv_pos)
  have htest_isR : evalW s1 (Code.wld "isRoot" (Code.wv "u_old")) = some 0 := by
    simpa [s1, State.charge, State.setW, Code.wld, Code.wv, u_old, v, hisRoot] using evalW_load (evalW_var s1 "u_old") hu_isRoot
  have h3 : Runs (.wset "w_new" (Code.wv "nextFree")) s2 s3 := Runs.wset rfl
  have h4 : Runs (.wset "nextFree" (Code.wv "nextFree" +ʷ Code.wl 1)) s3 s4 :=
    Runs.wset (evalW_add (evalW_var s3 "nextFree") (evalW_lit hcap1) hw_cap)
  have h5 : Runs (.wstore "item" (Code.wv "w_new") (Code.wv "v_dec")) s4 s5 :=
    Runs.wstore (evalW_var s4 "w_new") (evalW_var s4 "v_dec") hw_item
  have h6 : Runs (.vstore "key" (Code.wv "w_new") (Code.vv "k_dec")) s5 s6 :=
    Runs.vstore (evalW_var s5 "w_new") (evalV_var s5 "k_dec") hw_key
  have h7 : Runs (.wstore "next" (Code.wv "w_new") (Code.wv "NONE")) s6 s7 :=
    Runs.wstore (evalW_var s6 "w_new") (evalW_var s6 "NONE") hw_next
  have h8 : Runs (.wstore "isRoot" (Code.wv "w_new") (Code.wl 1)) s7 s8 :=
    Runs.wstore (evalW_var s7 "w_new") (evalW_lit hcap1) hw_isRoot
  have h9 : Runs (.wstore "item" (Code.wv "u_old") (Code.wv "NONE")) s8 s9 :=
    Runs.wstore (evalW_var s8 "u_old") (evalW_var s8 "NONE") hu_item
  have h10 : Runs (.wstore "pos" (Code.wv "v_dec") (Code.wv "w_new")) s9 s10 :=
    Runs.wstore (evalW_var s9 "v_dec") (evalW_var s9 "w_new") hv_pos
  have h11 : Runs (.wset "ru" (Code.wld "rank" (Code.wv "u_old"))) s10 s11 :=
    Runs.wset (evalW_load (evalW_var s10 "u_old") hu_rank)
  have htest_ru : evalW s11 (Code.wv "ru" <ʷ Code.wl 3) = some 1 := by
    have hlt := evalW_lt (evalW_var s11 "ru") (evalW_lit hcap3) hcap1
    simpa [s11, State.charge, State.setW, Code.wv, Code.wl, ru, u_old, v, hru_lt] using hlt
  have h13 : Runs (.wstore "rank" (Code.wv "w_new") (Code.wl 0)) s12 s13 :=
    Runs.wstore (evalW_var s12 "w_new") (evalW_lit hcap0) hw_rank
  have h14 : Runs (.wstore "child" (Code.wv "w_new") (Code.wv "NONE")) s13 s14 :=
    Runs.wstore (evalW_var s13 "w_new") (evalW_var s13 "NONE") hw_child
  have h15 : Runs (.wstore "roots" (Code.wv "rootsLen") (Code.wv "w_new")) s14 s15 :=
    Runs.wstore (evalW_var s14 "rootsLen") (evalW_var s14 "w_new") hrl_roots
  have h16 : Runs (.wset "rootsLen" (Code.wv "rootsLen" +ʷ Code.wl 1)) s15 s16 :=
    Runs.wset (evalW_add (evalW_var s15 "rootsLen") (evalW_lit hcap1) hrl_cap)
  have hs16_key : s16.va "key" min0 = st.va "key" min0 := by
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      State.charge, State.setW, State.storeW, State.storeV, min0, w, hmin_ne_w]
  let cmpBit : ℕ := if k ≤ st.va "key" min0 then 1 else 0
  let s17 := (s16.setW "cmp" cmpBit).charge 1
  have h17 : Runs (.vle "cmp" (Code.vv "k_dec") (Code.vld "key" (Code.wv "minIdx"))) s16 s17 := by
    have hv_load : evalV realOps s16 (Code.vld "key" (Code.wv "minIdx")) = some (st.va "key" min0) := by
      rw [← hs16_key]
      exact evalV_load (evalW_var s16 "minIdx") hmin_key
    exact Runs.vle (evalV_var s16 "k_dec") hv_load hcap1
  let s18 := s17.charge 1
  by_cases hkle : k ≤ st.va "key" min0
  · let s19 := (s18.setW "minIdx" w).charge 1
    have h18 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "w_new")) .skip) s17 s19 :=
      Runs.ite_true (k := 1) (by simp [s17, cmpBit, hkle, Code.wv, State.charge, State.setW]) (by decide)
        (Runs.wset (evalW_var s18 "w_new"))
    have hrun : Runs Code.stmtDecreaseKey st s19 := by
      refine Runs.seq h1 (Runs.ite_false htest_isR ?_)
      exact Runs.seq h3 (Runs.seq h4 (Runs.seq h5 (Runs.seq h6 (Runs.seq h7 (Runs.seq h8
        (Runs.seq h9 (Runs.seq h10 (Runs.seq h11 (Runs.seq (Runs.ite_true htest_ru (by decide)
          (Runs.seq h13 h14)) (Runs.seq h15 (Runs.seq h16 (Runs.seq h17 h18))))))))))))
    refine ⟨s19, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s19, State.charge, State.setW, hkle, k, min0, w]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u_old, w, v, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, k]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, v]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, rl]
    · intro i; rfl
  · let s19 := s18.charge 1
    have h18 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "w_new")) .skip) s17 s19 :=
      Runs.ite_false (by simp [s17, cmpBit, hkle, Code.wv, State.charge, State.setW]) (Runs.skip s18)
    have hrun : Runs Code.stmtDecreaseKey st s19 := by
      refine Runs.seq h1 (Runs.ite_false htest_isR ?_)
      exact Runs.seq h3 (Runs.seq h4 (Runs.seq h5 (Runs.seq h6 (Runs.seq h7 (Runs.seq h8
        (Runs.seq h9 (Runs.seq h10 (Runs.seq h11 (Runs.seq (Runs.ite_true htest_ru (by decide)
          (Runs.seq h13 h14)) (Runs.seq h15 (Runs.seq h16 (Runs.seq h17 h18))))))))))))
    refine ⟨s19, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, hkle, k, min0]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u_old, w, v, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, k]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, noneVal]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, v]
    · intro i; simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, rl]
    · intro i; rfl

private theorem exec_stmtDecreaseKey_ge_three {st : Memory}
    (hcap3 : 3 < st.cap)
    (hw_cap : st.w "nextFree" + 1 < st.cap)
    (hrl_cap : st.w "rootsLen" + 1 < st.cap)
    (hv_pos : st.w "v_dec" < st.wlen "pos")
    (hu_isRoot : st.wa "pos" (st.w "v_dec") < st.wlen "isRoot")
    (hu_item : st.wa "pos" (st.w "v_dec") < st.wlen "item")
    (hu_rank : st.wa "pos" (st.w "v_dec") < st.wlen "rank")
    (hu_child : st.wa "pos" (st.w "v_dec") < st.wlen "child")
    (hc1_next : st.wa "child" (st.wa "pos" (st.w "v_dec")) < st.wlen "next")
    (hc2_next : st.wa "next" (st.wa "child" (st.wa "pos" (st.w "v_dec"))) < st.wlen "next")
    (hw_item : st.w "nextFree" < st.wlen "item")
    (hw_key : st.w "nextFree" < st.vlen "key")
    (hw_next : st.w "nextFree" < st.wlen "next")
    (hw_isRoot : st.w "nextFree" < st.wlen "isRoot")
    (hw_rank : st.w "nextFree" < st.wlen "rank")
    (hw_child : st.w "nextFree" < st.wlen "child")
    (hrl_roots : st.w "rootsLen" < st.wlen "roots")
    (hmin_key : st.w "minIdx" < st.vlen "key")
    (hc1_ne_w : st.wa "child" (st.wa "pos" (st.w "v_dec")) ≠ st.w "nextFree")
    (hc2_ne_w : st.wa "next" (st.wa "child" (st.wa "pos" (st.w "v_dec"))) ≠ st.w "nextFree")
    (hmin_ne_w : st.w "minIdx" ≠ st.w "nextFree")
    (hisRoot : st.wa "isRoot" (st.wa "pos" (st.w "v_dec")) = 0)
    (hru_ge : 3 ≤ st.wa "rank" (st.wa "pos" (st.w "v_dec"))) :
    let u_old := st.wa "pos" (st.w "v_dec")
    let c1 := st.wa "child" u_old
    let c2 := st.wa "next" c1
    ∃ st' : Memory,
      Runs Code.stmtDecreaseKey st st' ∧
      st'.cost ≤ st.cost + 26 ∧
      HeapUpdateFrame st st' ∧
      st'.w "nextFree" = st.w "nextFree" + 1 ∧
      st'.w "rootsLen" = st.w "rootsLen" + 1 ∧
      st'.w "minIdx" = (if st.v "k_dec" ≤ st.va "key" (st.w "minIdx")
                        then st.w "nextFree" else st.w "minIdx") ∧
      (∀ i, st'.wa "item" i = if i = u_old then st.w "NONE"
                              else if i = st.w "nextFree" then st.w "v_dec" else st.wa "item" i) ∧
      (∀ i, st'.va "key" i = if i = st.w "nextFree" then st.v "k_dec" else st.va "key" i) ∧
      (∀ i, st'.wa "rank" i = if i = st.w "nextFree" then st.wa "rank" u_old - 2 else st.wa "rank" i) ∧
      (∀ i, st'.wa "child" i = if i = st.w "nextFree" then st.wa "next" c2 else st.wa "child" i) ∧
      (∀ i, st'.wa "next" i = if i = c2 then st.w "NONE"
                              else if i = st.w "nextFree" then st.w "NONE" else st.wa "next" i) ∧
      (∀ i, st'.wa "isRoot" i = if i = st.w "nextFree" then 1 else st.wa "isRoot" i) ∧
      (∀ i, st'.wa "pos" i = if i = st.w "v_dec" then st.w "nextFree" else st.wa "pos" i) ∧
      (∀ i, st'.wa "roots" i = if i = st.w "rootsLen" then st.w "nextFree" else st.wa "roots" i) ∧
      (∀ i, st'.wa "A" i = st.wa "A" i) := by
  have hcap1 : 1 < st.cap := by omega
  have hcap2 : 2 < st.cap := by omega
  let v := st.w "v_dec"
  let k := st.v "k_dec"
  let u_old := st.wa "pos" v
  let w := st.w "nextFree"
  let rl := st.w "rootsLen"
  let noneVal := st.w "NONE"
  let min0 := st.w "minIdx"
  let ru := st.wa "rank" u_old
  let c1 := st.wa "child" u_old
  let c2 := st.wa "next" c1
  let c2_next := st.wa "next" c2
  let s1 := (st.setW "u_old" u_old).charge 1
  let s2 := s1.charge 1
  let s3 := (s2.setW "w_new" w).charge 1
  let s4 := (s3.setW "nextFree" (w + 1)).charge 1
  let s5 := (s4.storeW "item" w v).charge 1
  let s6 := (s5.storeV "key" w k).charge 1
  let s7 := (s6.storeW "next" w noneVal).charge 1
  let s8 := (s7.storeW "isRoot" w 1).charge 1
  let s9 := (s8.storeW "item" u_old noneVal).charge 1
  let s10 := (s9.storeW "pos" v w).charge 1
  let s11 := (s10.setW "ru" ru).charge 1
  let s12 := s11.charge 1
  let s13 := (s12.storeW "rank" w (ru - 2)).charge 1
  let s14 := (s13.setW "c1" c1).charge 1
  let s15 := (s14.setW "c2" c2).charge 1
  let s16 := (s15.storeW "child" w c2_next).charge 1
  let s17 := (s16.storeW "next" c2 noneVal).charge 1
  let s18 := (s17.storeW "roots" rl w).charge 1
  let s19 := (s18.setW "rootsLen" (rl + 1)).charge 1
  have h1 : Runs (.wset "u_old" (Code.wld "pos" (Code.wv "v_dec"))) st s1 :=
    Runs.wset (evalW_load (evalW_var st "v_dec") hv_pos)
  have htest_isR : evalW s1 (Code.wld "isRoot" (Code.wv "u_old")) = some 0 := by
    simpa [s1, State.charge, State.setW, Code.wld, Code.wv, u_old, v, hisRoot] using evalW_load (evalW_var s1 "u_old") hu_isRoot
  have h3 : Runs (.wset "w_new" (Code.wv "nextFree")) s2 s3 := Runs.wset rfl
  have h4 : Runs (.wset "nextFree" (Code.wv "nextFree" +ʷ Code.wl 1)) s3 s4 :=
    Runs.wset (evalW_add (evalW_var s3 "nextFree") (evalW_lit hcap1) hw_cap)
  have h5 : Runs (.wstore "item" (Code.wv "w_new") (Code.wv "v_dec")) s4 s5 :=
    Runs.wstore (evalW_var s4 "w_new") (evalW_var s4 "v_dec") hw_item
  have h6 : Runs (.vstore "key" (Code.wv "w_new") (Code.vv "k_dec")) s5 s6 :=
    Runs.vstore (evalW_var s5 "w_new") (evalV_var s5 "k_dec") hw_key
  have h7 : Runs (.wstore "next" (Code.wv "w_new") (Code.wv "NONE")) s6 s7 :=
    Runs.wstore (evalW_var s6 "w_new") (evalW_var s6 "NONE") hw_next
  have h8 : Runs (.wstore "isRoot" (Code.wv "w_new") (Code.wl 1)) s7 s8 :=
    Runs.wstore (evalW_var s7 "w_new") (evalW_lit hcap1) hw_isRoot
  have h9 : Runs (.wstore "item" (Code.wv "u_old") (Code.wv "NONE")) s8 s9 :=
    Runs.wstore (evalW_var s8 "u_old") (evalW_var s8 "NONE") hu_item
  have h10 : Runs (.wstore "pos" (Code.wv "v_dec") (Code.wv "w_new")) s9 s10 :=
    Runs.wstore (evalW_var s9 "v_dec") (evalW_var s9 "w_new") hv_pos
  have h11 : Runs (.wset "ru" (Code.wld "rank" (Code.wv "u_old"))) s10 s11 :=
    Runs.wset (evalW_load (evalW_var s10 "u_old") hu_rank)
  have htest_ru : evalW s11 (Code.wv "ru" <ʷ Code.wl 3) = some 0 := by
    have hlt := evalW_lt (evalW_var s11 "ru") (evalW_lit hcap3) hcap1
    have hnot : ¬ (ru < 3) := by dsimp only [ru, u_old, v]; omega
    simpa [s11, State.charge, State.setW, Code.wv, Code.wl, ru, hnot] using hlt
  have h13 : Runs (.wstore "rank" (Code.wv "w_new") (Code.wv "ru" -ʷ Code.wl 2)) s12 s13 :=
    Runs.wstore (evalW_var s12 "w_new") (evalW_sub (evalW_var s12 "ru") (evalW_lit hcap2)) hw_rank
  have h14 : Runs (.wset "c1" (Code.wld "child" (Code.wv "u_old"))) s13 s14 :=
    Runs.wset (evalW_load (evalW_var s13 "u_old") hu_child)
  have hs14_next_c1 : s14.wa "next" c1 = c2 := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      State.charge, State.setW, State.storeW, State.storeV, c1, u_old, v, w, hc1_ne_w, c2]
  have h15 : Runs (.wset "c2" (Code.wld "next" (Code.wv "c1"))) s14 s15 := by
    have hl : evalW s14 (Code.wld "next" (Code.wv "c1")) = some c2 := by
      rw [← hs14_next_c1]
      exact evalW_load (evalW_var s14 "c1") hc1_next
    exact Runs.wset hl
  have hs15_next_c2 : s15.wa "next" c2 = c2_next := by
    simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      State.charge, State.setW, State.storeW, State.storeV, c2, c1, u_old, v, w, hc2_ne_w, c2_next]
  have h16 : Runs (.wstore "child" (Code.wv "w_new") (Code.wld "next" (Code.wv "c2"))) s15 s16 := by
    have hl : evalW s15 (Code.wld "next" (Code.wv "c2")) = some c2_next := by
      rw [← hs15_next_c2]
      exact evalW_load (evalW_var s15 "c2") hc2_next
    exact Runs.wstore (evalW_var s15 "w_new") hl hw_child
  have h17 : Runs (.wstore "next" (Code.wv "c2") (Code.wv "NONE")) s16 s17 :=
    Runs.wstore (evalW_var s16 "c2") (evalW_var s16 "NONE") hc2_next
  have h18 : Runs (.wstore "roots" (Code.wv "rootsLen") (Code.wv "w_new")) s17 s18 :=
    Runs.wstore (evalW_var s17 "rootsLen") (evalW_var s17 "w_new") hrl_roots
  have h19 : Runs (.wset "rootsLen" (Code.wv "rootsLen" +ʷ Code.wl 1)) s18 s19 :=
    Runs.wset (evalW_add (evalW_var s18 "rootsLen") (evalW_lit hcap1) hrl_cap)
  have hs19_key : s19.va "key" min0 = st.va "key" min0 := by
    simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      State.charge, State.setW, State.storeW, State.storeV, min0, w, hmin_ne_w]
  let cmpBit : ℕ := if k ≤ st.va "key" min0 then 1 else 0
  let s20 := (s19.setW "cmp" cmpBit).charge 1
  have h20 : Runs (.vle "cmp" (Code.vv "k_dec") (Code.vld "key" (Code.wv "minIdx"))) s19 s20 := by
    have hv_load : evalV realOps s19 (Code.vld "key" (Code.wv "minIdx")) = some (st.va "key" min0) := by
      rw [← hs19_key]
      exact evalV_load (evalW_var s19 "minIdx") hmin_key
    exact Runs.vle (evalV_var s19 "k_dec") hv_load hcap1
  let s21 := s20.charge 1
  by_cases hkle : k ≤ st.va "key" min0
  · let s22 := (s21.setW "minIdx" w).charge 1
    have h21 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "w_new")) .skip) s20 s22 :=
      Runs.ite_true (k := 1) (by simp [s20, cmpBit, hkle, Code.wv, State.charge, State.setW]) (by decide)
        (Runs.wset (evalW_var s21 "w_new"))
    have hrun : Runs Code.stmtDecreaseKey st s22 := by
      refine Runs.seq h1 (Runs.ite_false htest_isR ?_)
      exact Runs.seq h3 (Runs.seq h4 (Runs.seq h5 (Runs.seq h6 (Runs.seq h7 (Runs.seq h8
        (Runs.seq h9 (Runs.seq h10 (Runs.seq h11 (Runs.seq (Runs.ite_false htest_ru
          (Runs.seq h13 (Runs.seq h14 (Runs.seq h15 (Runs.seq h16 h17)))))
          (Runs.seq h18 (Runs.seq h19 (Runs.seq h20 h21))))))))))))
    refine ⟨s22, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s22, State.charge, State.setW, hkle, k, min0, w]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u_old, w, v, noneVal]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, k]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, ru, u_old, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, c2_next, c2, c1, u_old, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, c2, c1, u_old, v, noneVal]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, rl]
    · intro i; rfl
  · let s22 := s21.charge 1
    have h21 : Runs (.ite (Code.wv "cmp") (.wset "minIdx" (Code.wv "w_new")) .skip) s20 s22 :=
      Runs.ite_false (by simp [s20, cmpBit, hkle, Code.wv, State.charge, State.setW]) (Runs.skip s21)
    have hrun : Runs Code.stmtDecreaseKey st s22 := by
      refine Runs.seq h1 (Runs.ite_false htest_isR ?_)
      exact Runs.seq h3 (Runs.seq h4 (Runs.seq h5 (Runs.seq h6 (Runs.seq h7 (Runs.seq h8
        (Runs.seq h9 (Runs.seq h10 (Runs.seq h11 (Runs.seq (Runs.ite_false htest_ru
          (Runs.seq h13 (Runs.seq h14 (Runs.seq h15 (Runs.seq h16 h17)))))
          (Runs.seq h18 (Runs.seq h19 (Runs.seq h20 h21))))))))))))
    refine ⟨s22, hrun, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV]; omega
    · refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro a ha i; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
    · simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, hkle, k, min0]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, u_old, w, v, noneVal]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, k]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, ru, u_old, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, c2_next, c2, c1, u_old, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, c2, c1, u_old, v, noneVal]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, v]
    · intro i; simp [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        State.charge, State.setW, State.storeW, State.storeV, w, rl]
    · intro i; rfl

/-! ### Main Theorem 2: `run_decreaseKey` -/

theorem run_decreaseKey {G : Graph} {st0 st : Memory} {F : List HTree} {v : Fin G.n} {k : ℝ≥0}
    (gm : GraphMem G st)
    (hi0 : HeapInv G st0 F)
    (hw_agree : ∀ r ∈ (["maxRankCap", "NONE", "nextFree", "rootsLen", "minIdx"] : List String),
      st.w r = st0.w r)
    (hwa_agree : ∀ a ∈ (["item", "rank", "child", "next", "isRoot", "pos", "roots", "A", "reach", "settled"] : List String),
      ∀ i, st.wa a i = st0.wa a i)
    (hkey_agree : ∀ i, st.va "key" i = st0.va "key" i)
    (hother : ∀ u : Fin G.n, u ≠ v → st.va "dist" u.val = st0.va "dist" u.val)
    (hv_elig : Eligible G st0 v)
    (hv_dec_lt : k ≤ st0.va "dist" v.val)
    (hv_dist : st.va "dist" v.val = k)
    (hv_dec : st.w "v_dec" = v.val)
    (hk_dec : st.v "k_dec" = k)
    (hnf : st.w "nextFree" < G.n + G.m) :
    ∃ (st' : Memory) (F' : List HTree),
      Runs Code.stmtDecreaseKey st st' ∧
      GraphMem G st' ∧
      HeapInv G st' F' ∧
      st'.w "nextFree" ≤ st.w "nextFree" + 1 ∧
      F'.length + forestHollowDeg st' F' ≤ F.length + forestHollowDeg st0 F + 3 ∧
      st'.cost ≤ st.cost + 26 ∧
      HeapUpdateFrame st st' := by
  have hcap := gm.cap_bounds
  have hnf_eq : st.w "nextFree" = st0.w "nextFree" := hw_agree "nextFree" (by simp)
  have hnone_eq : st.w "NONE" = st0.w "NONE" := hw_agree "NONE" (by simp)
  have hrl_eq : st.w "rootsLen" = st0.w "rootsLen" := hw_agree "rootsLen" (by simp)
  have hmin_eq : st.w "minIdx" = st0.w "minIdx" := hw_agree "minIdx" (by simp)
  have hmrc_eq : st.w "maxRankCap" = st0.w "maxRankCap" := hw_agree "maxRankCap" (by simp)
  let u_old := st0.wa "pos" v.val
  have hu_pos_eq : st.wa "pos" (st.w "v_dec") = u_old := by
    rw [hv_dec, hwa_agree "pos" (by simp)]
  obtain ⟨hu_mem, hu_item0⟩ := hi0.elig_pos v hv_elig
  have hu_lt_nf : u_old < st0.w "nextFree" := hi0.forestNodes_lt hu_mem
  have hu_full0 : st0.wa "item" u_old ≠ st0.w "NONE" := by
    rw [hu_item0, ← hnone_eq, gm.w_NONE]; have := v.isLt; omega
  have hu_key0 : st0.va "key" u_old = st0.va "dist" v.val := by
    rcases hi0.node_item u_old hu_mem with hhol | ⟨v', hv'item, _, _, hv'key⟩
    · exact (hu_full0 hhol).elim
    · have hvv' : v' = v := Fin.ext (hv'item.symm.trans hu_item0)
      subst hvv'; exact hv'key
  have hk_le_key0 : k ≤ st0.va "key" u_old := hu_key0.symm ▸ hv_dec_lt
  obtain ⟨t0, ht0_mem, hu_in_t0⟩ := List.mem_flatMap.mp hu_mem
  obtain ⟨pre, post, hF_eq⟩ := List.append_of_mem ht0_mem
  have hflat_nd : (pre.flatMap HTree.nodes ++ (t0.nodes ++ post.flatMap HTree.nodes)).Nodup := by
    have hnd := hi0.nodup
    rw [hF_eq] at hnd
    simpa [forestNodes, List.flatMap_append, List.flatMap_cons] using hnd
  have ht0_nd : t0.nodes.Nodup := (List.nodup_append.mp (List.nodup_append.mp hflat_nd).2.1).1
  have hmem_other : ∀ t ∈ pre ++ post, t ∈ F := by
    intro t ht; rw [hF_eq]; simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto
  have hdisj_t0 : ∀ t ∈ pre ++ post, ∀ x ∈ t.nodes, x ∉ t0.nodes := by
    intro t ht x hx hxt0
    rcases List.mem_append.mp ht with hpre | hpost
    · exact (List.nodup_append.mp hflat_nd).2.2 x (List.mem_flatMap.mpr ⟨t, hpre, hx⟩)
        x (List.mem_append_left _ hxt0) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp hflat_nd).2.1).2.2 x hxt0
        x (List.mem_flatMap.mpr ⟨t, hpost, hx⟩) rfl
  obtain ⟨tmin, htmin_mem, hroot_min, hmin_all⟩ :
      ∃ t ∈ F, t.root = st0.w "minIdx" ∧ ∀ t' ∈ F, st0.va "key" t.root ≤ st0.va "key" t'.root := by
    rcases hi0.min_spec with ⟨hnil, _⟩ | hspec
    · subst hnil; simp at ht0_mem
    · exact hspec
  have hmin_lt_nf : st0.w "minIdx" < st0.w "nextFree" :=
    hroot_min ▸ (hi0.trees_valid tmin htmin_mem).mem_lt tmin.root_mem_nodes
  have hisRoot_u : st0.wa "isRoot" u_old = (if u_old = t0.root then 1 else 0) := by
    have h := (hi0.trees_valid t0 ht0_mem).isRoot_of_mem ht0_nd hu_in_t0
    simpa using h
  -- Split on whether u_old is the root of t0
  by_cases hu_root : u_old = t0.root
  · -- Case 1: u_old is a root; update key in place, F' = F
    have hisR_st : st.wa "isRoot" (st.wa "pos" (st.w "v_dec")) ≠ 0 := by
      rw [hu_pos_eq, hwa_agree "isRoot" (by simp), hisRoot_u, ite_eq_left hu_root]; decide
    obtain ⟨st', hrun, hcost, hframe, hnf', hrl', hmin', hwa', hkey'⟩ :=
      exec_stmtDecreaseKey_root (by omega)
        (by rw [hv_dec, gm.len_pos]; exact v.isLt)
        (by rw [hu_pos_eq, gm.len_isRoot]; omega)
        (by rw [hu_pos_eq, gm.len_key]; omega)
        (by rw [hmin_eq, gm.len_key]; omega)
        hisR_st
    have gm' : GraphMem G st' := hframe.graphMem gm
    have hnone' : st'.w "NONE" = st0.w "NONE" := (hframe.w_static "NONE" (by simp)).trans hnone_eq
    have hmrc' : st'.w "maxRankCap" = st0.w "maxRankCap" :=
      (hframe.w_static "maxRankCap" (by simp)).trans hmrc_eq
    have hwa0 : ∀ a ∈ (["item", "rank", "child", "next", "isRoot", "pos", "roots", "A", "reach", "settled"] : List String),
        ∀ i, st'.wa a i = st0.wa a i := fun a ha i => (hwa' a i).trans (hwa_agree a ha i)
    have helig_iff : ∀ w : Fin G.n, Eligible G st' w ↔ Eligible G st0 w := by
      intro w; simp only [Eligible, hwa0 "reach" (by simp), hwa0 "settled" (by simp)]
    have hkey_eq' : ∀ i, st'.va "key" i = if i = u_old then k else st0.va "key" i := by
      intro i
      rw [hkey' i, hu_pos_eq, hk_dec, hkey_agree i]
    have hhi' : HeapInv G st' F := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hi0.nodup, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hnf']; omega
      · rw [hrl', hrl_eq, hi0.rootsLen_eq]
      · intro i hi; rw [hwa0 "roots" (by simp), hi0.roots_eq i hi]
      · intro t ht
        rw [hF_eq] at ht
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hpre | ht_eq | hpost
        · have ht_mem := hmem_other t (List.mem_append_left _ hpre)
          have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht_mem
          exact (hi0.trees_valid t ht_mem).congr hnd_t hnone' (by rw [hnf', hnf_eq])
            (fun x _ => hwa0 "isRoot" (by simp) x)
            (fun x _ => hwa0 "item" (by simp) x)
            (fun x hx => by
              have hne : x ≠ u_old := fun h => hdisj_t0 t (List.mem_append_left _ hpre) x hx (h ▸ hu_in_t0)
              rw [hkey_eq', ite_eq_right hne])
            (fun x _ => hwa0 "rank" (by simp) x)
            (fun x _ => hwa0 "child" (by simp) x)
            (fun x _ _ => hwa0 "next" (by simp) x)
        · rw [ht_eq]
          have hv_dec : HTree.Valid (st0.storeV "key" t0.root k) true t0 :=
            (hi0.trees_valid t0 ht0_mem).decrease_root_key ht0_nd (hu_root ▸ hk_le_key0)
          exact hv_dec.congr ht0_nd hnone' (by dsimp only [State.storeV]; rw [hnf', hnf_eq])
            (fun x _ => hwa0 "isRoot" (by simp) x)
            (fun x _ => hwa0 "item" (by simp) x)
            (fun x _ => by simp [hkey_eq', State.storeV, hu_root])
            (fun x _ => hwa0 "rank" (by simp) x)
            (fun x _ => hwa0 "child" (by simp) x)
            (fun x _ _ => hwa0 "next" (by simp) x)
        · have ht_mem := hmem_other t (List.mem_append_right _ hpost)
          have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht_mem
          exact (hi0.trees_valid t ht_mem).congr hnd_t hnone' (by rw [hnf', hnf_eq])
            (fun x _ => hwa0 "isRoot" (by simp) x)
            (fun x _ => hwa0 "item" (by simp) x)
            (fun x hx => by
              have hne : x ≠ u_old := fun h => hdisj_t0 t (List.mem_append_right _ hpost) x hx (h ▸ hu_in_t0)
              rw [hkey_eq', ite_eq_right hne])
            (fun x _ => hwa0 "rank" (by simp) x)
            (fun x _ => hwa0 "child" (by simp) x)
            (fun x _ _ => hwa0 "next" (by simp) x)
      · intro t ht; rw [hwa0 "item" (by simp), hnone']; exact hi0.roots_full t ht
      · intro i hi; rw [hwa0 "A" (by simp), hnone']; exact hi0.A_empty i (hmrc' ▸ hi)
      · intro x hx
        by_cases hxu : x = u_old
        · subst hxu
          refine Or.inr ⟨v, ?_, (helig_iff v).mpr hv_elig, ?_, ?_⟩
          · rw [hwa0 "item" (by simp), hu_item0]
          · rw [hwa0 "pos" (by simp)]
          · rw [hkey_eq', ite_eq_left rfl, hframe.va_static "dist" (by simp) v.val, hv_dist]
        · rw [hwa0 "item" (by simp), hnone']
          rcases hi0.node_item x hx with hhol | ⟨w, hwitem, hwelig, hwpos, hwkey⟩
          · exact Or.inl hhol
          · have hwv : w ≠ v := fun heq => hxu (hwpos.symm.trans (heq ▸ rfl))
            refine Or.inr ⟨w, hwitem, (helig_iff w).mpr hwelig, ?_, ?_⟩
            · rw [hwa0 "pos" (by simp), hwpos]
            · rw [hkey_eq', ite_eq_right hxu, hwkey,
                hframe.va_static "dist" (by simp) w.val, hother w hwv]
      · intro w hw
        rw [hwa0 "pos" (by simp), hwa0 "item" (by simp)]
        exact hi0.elig_pos w ((helig_iff w).mp hw)
      · intro w hw
        rw [hwa0 "pos" (by simp), hnone']
        exact hi0.not_elig_pos w (fun h => hw ((helig_iff w).mpr h))
      · refine Or.inr ?_
        have hmin'_eq : st'.w "minIdx" =
            if k ≤ (if st0.w "minIdx" = u_old then k else st0.va "key" (st0.w "minIdx"))
            then u_old else st0.w "minIdx" := by
          rw [hmin', hk_dec, hmin_eq, hu_pos_eq, hkey_agree]
        by_cases hkle : k ≤ (if st0.w "minIdx" = u_old then k else st0.va "key" (st0.w "minIdx"))
        · refine ⟨t0, ht0_mem, ?_, ?_⟩
          · rw [hmin'_eq, ite_eq_left hkle, hu_root]
          · intro t' ht'
            rw [hkey_eq', ite_eq_left hu_root.symm]
            by_cases ht'u : t'.root = u_old
            · rw [hkey_eq', ite_eq_left ht'u]
            · rw [hkey_eq', ite_eq_right ht'u]
              by_cases hmu : st0.w "minIdx" = u_old
              · have h1 : st0.va "key" u_old ≤ st0.va "key" t'.root := by
                  rw [← hmu, ← hroot_min]; exact hmin_all t' ht'
                exact hk_le_key0.trans h1
              · rw [ite_eq_right hmu] at hkle
                exact hkle.trans (hroot_min ▸ hmin_all t' ht')
        · have hmu : st0.w "minIdx" ≠ u_old := by
            intro heq; apply hkle; rw [ite_eq_left heq]
          rw [ite_eq_right hmu] at hkle
          refine ⟨tmin, htmin_mem, ?_, ?_⟩
          · rw [hmin'_eq, ite_eq_right (by rw [ite_eq_right hmu]; exact hkle), hroot_min]
          · intro t' ht'
            have htm_ne : tmin.root ≠ u_old := hroot_min.symm ▸ hmu
            rw [hkey_eq', ite_eq_right htm_ne]
            by_cases ht'u : t'.root = u_old
            · rw [hkey_eq', ite_eq_left ht'u]
              exact le_of_not_ge (hroot_min.symm ▸ hkle)
            · rw [hkey_eq', ite_eq_right ht'u]
              exact hmin_all t' ht'
    have hdeg_eq : forestHollowDeg st' F = forestHollowDeg st0 F := by
      simp only [forestHollowDeg]
      congr 1
      exact List.map_congr_left fun t _ => HTree.hollowDeg_congr hnone' fun x _ => hwa0 "item" (by simp) x
    exact ⟨st', F, hrun, gm', hhi', by omega, by omega, hcost, hframe⟩
  · -- Case 2: u_old is NOT a root (isRoot[u_old] = 0)
    have hisR_st : st.wa "isRoot" (st.wa "pos" (st.w "v_dec")) = 0 := by
      rw [hu_pos_eq, hwa_agree "isRoot" (by simp), hisRoot_u, ite_eq_right hu_root]
    let w := st.w "nextFree"
    have hw_eq : w = st0.w "nextFree" := hnf_eq
    have hrl_le_w : st.w "rootsLen" ≤ w := by
      rw [hrl_eq, hi0.rootsLen_eq, hw_eq]; exact hi0.rootsLen_le_nextFree
    have hfn_lt : ∀ x ∈ forestNodes F, x < w := fun x hx => hw_eq ▸ hi0.forestNodes_lt hx
    have hfn_ne : ∀ x ∈ forestNodes F, x ≠ w := fun x hx => Nat.ne_of_lt (hfn_lt x hx)
    have hmin_ne_w : st.w "minIdx" ≠ w := by rw [hmin_eq, hw_eq]; exact Nat.ne_of_lt hmin_lt_nf
    -- Split on rank[u_old] < 3 vs 3 ≤ rank[u_old]
    by_cases hru : st0.wa "rank" u_old < 3
    · -- Subcase 2a: rank[u_old] < 3
      have hru_st : st.wa "rank" (st.wa "pos" (st.w "v_dec")) < 3 := by
        rw [hu_pos_eq, hwa_agree "rank" (by simp)]; exact hru
      obtain ⟨st', hrun, hcost, hframe, hnf', hrl', hmin',
          hitem', hkey', hrank', hchild', hnext', hisRoot', hpos', hroots', hA'⟩ :=
        exec_stmtDecreaseKey_lt_three hcap.1 (by omega) (by omega)
          (by rw [hv_dec, gm.len_pos]; exact v.isLt)
          (by rw [hu_pos_eq, gm.len_isRoot]; omega)
          (by rw [hu_pos_eq, gm.len_item]; omega)
          (by rw [hu_pos_eq, gm.len_rank]; omega)
          (by rw [gm.len_item]; omega) (by rw [gm.len_key]; omega)
          (by rw [gm.len_next]; omega) (by rw [gm.len_isRoot]; omega)
          (by rw [gm.len_rank]; omega) (by rw [gm.len_child]; omega)
          (by rw [gm.len_roots]; omega)
          (by rw [hmin_eq, gm.len_key]; omega)
          hmin_ne_w hisR_st hru_st
      have gm' : GraphMem G st' := hframe.graphMem gm
      have hnone' : st'.w "NONE" = st0.w "NONE" := (hframe.w_static "NONE" (by simp)).trans hnone_eq
      have hmrc' : st'.w "maxRankCap" = st0.w "maxRankCap" :=
        (hframe.w_static "maxRankCap" (by simp)).trans hmrc_eq
      have hv_ne_none : v.val ≠ st'.w "NONE" := by
        rw [gm'.w_NONE]; have := v.isLt; omega
      have helig_iff : ∀ z : Fin G.n, Eligible G st' z ↔ Eligible G st0 z := by
        intro z
        simp only [Eligible, hframe.wa_static "reach" (by simp), hframe.wa_static "settled" (by simp),
          hwa_agree "reach" (by simp), hwa_agree "settled" (by simp)]
      have hitem_eq' : ∀ i, st'.wa "item" i =
          if i = u_old then st0.w "NONE" else if i = w then v.val else st0.wa "item" i := by
        intro i
        rw [hitem' i, hu_pos_eq, hnone_eq, hv_dec, hwa_agree "item" (by simp) i]
      have hkey_eq' : ∀ i, st'.va "key" i = if i = w then k else st0.va "key" i := by
        intro i; rw [hkey' i, hk_dec, hkey_agree i]
      have hpos_eq' : ∀ i, st'.wa "pos" i = if i = v.val then w else st0.wa "pos" i := by
        intro i; rw [hpos' i, hv_dec, hwa_agree "pos" (by simp) i]
      have ⟨ht0_hol_v, ht0_hol_deg⟩ :=
        (hi0.trees_valid t0 ht0_mem).hollow_lt_three ht0_nd hu_in_t0 hu_full0 hru
      let st_mid := st0.storeW "item" u_old (st0.w "NONE")
      have hvalid_old : ∀ t ∈ F, HTree.Valid st' true t := by
        intro t ht
        rw [hF_eq] at ht
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hpre | ht_eq | hpost
        · have ht_mem := hmem_other t (List.mem_append_left _ hpre)
          have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht_mem
          have hne_w : ∀ x ∈ t.nodes, x ≠ w := fun x hx => hfn_ne x (List.mem_flatMap.mpr ⟨t, ht_mem, hx⟩)
          have hne_u : ∀ x ∈ t.nodes, x ≠ u_old := fun x hx h =>
            hdisj_t0 t (List.mem_append_left _ hpre) x hx (h ▸ hu_in_t0)
          exact (hi0.trees_valid t ht_mem).congr hnd_t hnone' (by rw [hnf', hnf_eq]; omega)
            (fun x hx => by rw [hisRoot', ite_eq_right (hne_w x hx), hwa_agree "isRoot" (by simp)])
            (fun x hx => by rw [hitem_eq', ite_eq_right (hne_u x hx), ite_eq_right (hne_w x hx)])
            (fun x hx => by rw [hkey_eq', ite_eq_right (hne_w x hx)])
            (fun x hx => by rw [hrank', ite_eq_right (hne_w x hx), hwa_agree "rank" (by simp)])
            (fun x hx => by rw [hchild', ite_eq_right (hne_w x hx), hwa_agree "child" (by simp)])
            (fun x hx _ => by rw [hnext', ite_eq_right (hne_w x hx), hwa_agree "next" (by simp)])
        · rw [ht_eq]
          have hne_w : ∀ x ∈ t0.nodes, x ≠ w := fun x hx => hfn_ne x (List.mem_flatMap.mpr ⟨t0, ht0_mem, hx⟩)
          exact ht0_hol_v.congr ht0_nd hnone' (by dsimp only [State.storeW]; rw [hnf', hnf_eq]; omega)
            (fun x hx => by rw [hisRoot', ite_eq_right (hne_w x hx), hwa_agree "isRoot" (by simp)]; rfl)
            (fun x hx => by
              rw [hitem_eq', ite_eq_right (hne_w x hx)]
              by_cases hxu : x = u_old <;> simp [State.storeW, u_old, hxu])
            (fun x hx => by rw [hkey_eq', ite_eq_right (hne_w x hx)]; rfl)
            (fun x hx => by rw [hrank', ite_eq_right (hne_w x hx), hwa_agree "rank" (by simp)]; rfl)
            (fun x hx => by rw [hchild', ite_eq_right (hne_w x hx), hwa_agree "child" (by simp)]; rfl)
            (fun x hx _ => by rw [hnext', ite_eq_right (hne_w x hx), hwa_agree "next" (by simp)]; rfl)
        · have ht_mem := hmem_other t (List.mem_append_right _ hpost)
          have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht_mem
          have hne_w : ∀ x ∈ t.nodes, x ≠ w := fun x hx => hfn_ne x (List.mem_flatMap.mpr ⟨t, ht_mem, hx⟩)
          have hne_u : ∀ x ∈ t.nodes, x ≠ u_old := fun x hx h =>
            hdisj_t0 t (List.mem_append_right _ hpost) x hx (h ▸ hu_in_t0)
          exact (hi0.trees_valid t ht_mem).congr hnd_t hnone' (by rw [hnf', hnf_eq]; omega)
            (fun x hx => by rw [hisRoot', ite_eq_right (hne_w x hx), hwa_agree "isRoot" (by simp)])
            (fun x hx => by rw [hitem_eq', ite_eq_right (hne_u x hx), ite_eq_right (hne_w x hx)])
            (fun x hx => by rw [hkey_eq', ite_eq_right (hne_w x hx)])
            (fun x hx => by rw [hrank', ite_eq_right (hne_w x hx), hwa_agree "rank" (by simp)])
            (fun x hx => by rw [hchild', ite_eq_right (hne_w x hx), hwa_agree "child" (by simp)])
            (fun x hx _ => by rw [hnext', ite_eq_right (hne_w x hx), hwa_agree "next" (by simp)])
      have hvalid_new : HTree.Valid st' true (.node w []) := by
        simp only [HTree.Valid]
        refine ⟨by rw [hnf']; omega, by rw [hisRoot', ite_eq_left rfl]; rfl, ?_,
          fun _ hc => by simp at hc, ?_, fun _ hc => by simp at hc⟩
        · simp only [List.map_nil, HTree.ChildListRep]
          rw [hchild', ite_eq_left rfl, hframe.w_static "NONE" (by simp)]
        · have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
          have hitem_w : st'.wa "item" w = v.val := by
            rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
          have hrank_w : st'.wa "rank" w = 0 := by rw [hrank', ite_eq_left rfl]
          rw [hitem_w, ite_eq_left hv_ne_none, hrank_w]
          simp
      have hhi' : HeapInv G st' (F ++ [.node w []]) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hnf']; omega
        · rw [hrl', hrl_eq, hi0.rootsLen_eq]; simp
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < F.length
          · have hne_rl : i ≠ st.w "rootsLen" := by rw [hrl_eq, hi0.rootsLen_eq]; omega
            rw [hroots', ite_eq_right hne_rl, hwa_agree "roots" (by simp), hi0.roots_eq i hlt,
              List.getElem_append_left hlt]
          · have hi_eq : i = F.length := by omega
            subst hi_eq
            have heq_rl : F.length = st.w "rootsLen" := by rw [hrl_eq, hi0.rootsLen_eq]
            rw [hroots', ite_eq_left heq_rl, List.getElem_append_right le_rfl]
            simp [w]
        · intro t ht
          rcases List.mem_append.mp ht with htF | htnew
          · exact hvalid_old t htF
          · simp only [List.mem_singleton] at htnew; subst htnew; exact hvalid_new
        · intro t ht
          rcases List.mem_append.mp ht with htF | htnew
          · have hne_w : t.root ≠ w := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, htF, t.root_mem_nodes⟩)
            have hne_u : t.root ≠ u_old := by
              rw [hF_eq] at htF
              simp only [List.mem_append, List.mem_cons] at htF
              rcases htF with hpre | rfl | hpost
              · exact fun h => hdisj_t0 t (List.mem_append_left _ hpre) t.root t.root_mem_nodes (h ▸ hu_in_t0)
              · exact Ne.symm hu_root
              · exact fun h => hdisj_t0 t (List.mem_append_right _ hpost) t.root t.root_mem_nodes (h ▸ hu_in_t0)
            rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w, hnone']
            exact hi0.roots_full t htF
          · simp only [List.mem_singleton] at htnew; subst htnew
            have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            rw [HTree.root_node, hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            exact hv_ne_none
        · have hflat : forestNodes (F ++ [.node w []]) = forestNodes F ++ [w] := by
            simp [forestNodes, HTree.nodes]
          rw [hflat, List.nodup_append]
          exact ⟨hi0.nodup, List.nodup_singleton w, fun x hx y hy heq => by
            simp only [List.mem_singleton] at hy; subst hy; exact hfn_ne x hx heq⟩
        · intro i hi; rw [hA', hwa_agree "A" (by simp), hnone']; exact hi0.A_empty i (hmrc' ▸ hi)
        · intro x hx
          have hx' : x ∈ forestNodes F ∨ x = w := by simpa [forestNodes, HTree.nodes] using hx
          rcases hx' with hxF | rfl
          · by_cases hxu : x = u_old
            · subst hxu; rw [hitem_eq', ite_eq_left rfl, hnone']; exact Or.inl rfl
            · have hne_w : x ≠ w := hfn_ne x hxF
              rw [hitem_eq', ite_eq_right hxu, ite_eq_right hne_w, hnone']
              rcases hi0.node_item x hxF with hhol | ⟨z, hzitem, hzelig, hzpos, hzkey⟩
              · exact Or.inl hhol
              · have hzv : z ≠ v := fun heq => hxu (hzpos.symm.trans (heq ▸ rfl))
                refine Or.inr ⟨z, hzitem, (helig_iff z).mpr hzelig, ?_, ?_⟩
                · rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hzpos]
                · rw [hkey_eq', ite_eq_right hne_w, hzkey,
                    hframe.va_static "dist" (by simp) z.val, hother z hzv]
          · have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            refine Or.inr ⟨v, ?_, (helig_iff v).mpr hv_elig, ?_, ?_⟩
            · rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            · rw [hpos_eq', ite_eq_left rfl]
            · rw [hkey_eq', ite_eq_left rfl, hframe.va_static "dist" (by simp) v.val, hv_dist]
        · intro z hz
          by_cases hzv : z = v
          · subst hzv
            have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            rw [hpos_eq', ite_eq_left rfl, hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            exact ⟨by simp [forestNodes, HTree.nodes, w], rfl⟩
          · have hz0 : Eligible G st0 z := (helig_iff z).mp hz
            obtain ⟨hpmem, hpitem⟩ := hi0.elig_pos z hz0
            have hp_ne_w : st0.wa "pos" z.val ≠ w := hfn_ne _ hpmem
            have hp_ne_u : st0.wa "pos" z.val ≠ u_old := fun heq =>
              hzv (Fin.ext (hpitem.symm.trans (heq ▸ hu_item0)))
            rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hitem_eq',
              ite_eq_right hp_ne_u, ite_eq_right hp_ne_w, hpitem]
            exact ⟨by rw [forestNodes, List.flatMap_append]; exact List.mem_append_left _ hpmem, rfl⟩
        · intro z hz
          have hzv : z ≠ v := fun heq => hz ((helig_iff z).mpr (heq ▸ hv_elig))
          rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hnone']
          exact hi0.not_elig_pos z (fun h => hz ((helig_iff z).mpr h))
        · refine Or.inr ?_
          have hkey_F : ∀ t ∈ F, st'.va "key" t.root = st0.va "key" t.root := by
            intro t ht
            have hne : t.root ≠ w := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, ht, t.root_mem_nodes⟩)
            rw [hkey_eq', ite_eq_right hne]
          have hmin'_eq : st'.w "minIdx" =
              if k ≤ st0.va "key" tmin.root then w else tmin.root := by
            rw [hmin', hk_dec, hkey_agree, hmin_eq, hroot_min]
          by_cases hkle : k ≤ st0.va "key" tmin.root
          · refine ⟨.node w [], by simp, ?_, ?_⟩
            · rw [HTree.root_node, hmin'_eq, ite_eq_left hkle]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'F | ht'new
              · rw [HTree.root_node, hkey_eq', ite_eq_left rfl, hkey_F t' ht'F]
                exact hkle.trans (hmin_all t' ht'F)
              · simp only [List.mem_singleton] at ht'new; subst ht'new; exact le_rfl
          · refine ⟨tmin, List.mem_append_left _ htmin_mem, ?_, ?_⟩
            · rw [hmin'_eq, ite_eq_right hkle]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'F | ht'new
              · rw [hkey_F tmin htmin_mem, hkey_F t' ht'F]
                exact hmin_all t' ht'F
              · simp only [List.mem_singleton] at ht'new; subst ht'new
                rw [HTree.root_node, hkey_F tmin htmin_mem, hkey_eq', ite_eq_left rfl]
                exact le_of_not_ge hkle
      have hdeg_le : (F ++ [HTree.node w []]).length + forestHollowDeg st' (F ++ [HTree.node w []]) ≤
          F.length + forestHollowDeg st0 F + 3 := by
        have hdeg_new : HTree.hollowDeg st' (.node w []) = 0 := by
          have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
          simp only [HTree.hollowDeg, List.map_nil, List.sum_nil, add_zero]
          rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl, ite_eq_right hv_ne_none]
        have hdeg_other : ∀ t ∈ pre ++ post, HTree.hollowDeg st' t = HTree.hollowDeg st0 t := by
          intro t ht
          have ht_mem := hmem_other t ht
          refine HTree.hollowDeg_congr hnone' fun x hx => ?_
          have hne_w : x ≠ w := hfn_ne x (List.mem_flatMap.mpr ⟨t, ht_mem, hx⟩)
          have hne_u : x ≠ u_old := fun h => hdisj_t0 t ht x hx (h ▸ hu_in_t0)
          rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w]
        have hdeg_t0 : HTree.hollowDeg st' t0 = HTree.hollowDeg st_mid t0 := by
          refine HTree.hollowDeg_congr hnone' fun x hx => ?_
          have hne_w : x ≠ w := hfn_ne x (List.mem_flatMap.mpr ⟨t0, ht0_mem, hx⟩)
          rw [hitem_eq', ite_eq_right hne_w]
          by_cases hxu : x = u_old <;> simp [st_mid, State.storeW, hxu]
        have hpre_eq : pre.map (HTree.hollowDeg st') = pre.map (HTree.hollowDeg st0) :=
          List.map_congr_left fun t ht => hdeg_other t (List.mem_append_left _ ht)
        have hpost_eq : post.map (HTree.hollowDeg st') = post.map (HTree.hollowDeg st0) :=
          List.map_congr_left fun t ht => hdeg_other t (List.mem_append_right _ ht)
        simp only [forestHollowDeg, List.length_append, List.length_singleton,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hdeg_new, add_zero]
        rw [hF_eq]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          hpre_eq, hpost_eq, hdeg_t0]
        dsimp only [st_mid, u_old]
        omega
      exact ⟨st', F ++ [.node w []], hrun, gm', hhi', by omega, hdeg_le, hcost, hframe⟩
    · -- Subcase 2b: 3 ≤ rank[u_old]
      have hru_ge : 3 ≤ st0.wa "rank" u_old := by omega
      have hru_st : 3 ≤ st.wa "rank" (st.wa "pos" (st.w "v_dec")) := by
        rw [hu_pos_eq, hwa_agree "rank" (by simp)]; exact hru_ge
      obtain ⟨c1, c2, tail, t0', hc1_eq, hc1_lt, hc2_eq, hc2_lt, hc2_in_t0', _hc2_ne_t0,
          hc2_not_tail, htail_cl, htail_k, htail_rk, ht0'_root, hperm_t0, ht0'_valid,
          htail_valid, hdeg_t0⟩ :=
        (hi0.trees_valid t0 ht0_mem).hollow_ge_three ht0_nd hu_in_t0 hu_full0 hru_ge
      have hc1_st : st.wa "child" (st.wa "pos" (st.w "v_dec")) = c1.root := by
        rw [hu_pos_eq, hwa_agree "child" (by simp), ← hc1_eq]
      have hc2_st : st.wa "next" (st.wa "child" (st.wa "pos" (st.w "v_dec"))) = c2.root := by
        rw [hc1_st, hwa_agree "next" (by simp), ← hc2_eq]
      obtain ⟨st', hrun, hcost, hframe, hnf', hrl', hmin',
          hitem', hkey', hrank', hchild', hnext', hisRoot', hpos', hroots', hA'⟩ :=
        exec_stmtDecreaseKey_ge_three hcap.1 (by omega) (by omega)
          (by rw [hv_dec, gm.len_pos]; exact v.isLt)
          (by rw [hu_pos_eq, gm.len_isRoot]; omega)
          (by rw [hu_pos_eq, gm.len_item]; omega)
          (by rw [hu_pos_eq, gm.len_rank]; omega)
          (by rw [hu_pos_eq, gm.len_child]; omega)
          (by rw [hc1_st, gm.len_next]; omega)
          (by rw [hc2_st, gm.len_next]; omega)
          (by rw [gm.len_item]; omega) (by rw [gm.len_key]; omega)
          (by rw [gm.len_next]; omega) (by rw [gm.len_isRoot]; omega)
          (by rw [gm.len_rank]; omega) (by rw [gm.len_child]; omega)
          (by rw [gm.len_roots]; omega)
          (by rw [hmin_eq, gm.len_key]; omega)
          (by rw [hc1_st, hnf_eq]; exact Nat.ne_of_lt hc1_lt)
          (by rw [hc2_st, hnf_eq]; exact Nat.ne_of_lt hc2_lt)
          hmin_ne_w hisR_st hru_st
      have gm' : GraphMem G st' := hframe.graphMem gm
      have hnone' : st'.w "NONE" = st0.w "NONE" := (hframe.w_static "NONE" (by simp)).trans hnone_eq
      have hmrc' : st'.w "maxRankCap" = st0.w "maxRankCap" :=
        (hframe.w_static "maxRankCap" (by simp)).trans hmrc_eq
      have hv_ne_none : v.val ≠ st'.w "NONE" := by
        rw [gm'.w_NONE]; have := v.isLt; omega
      have helig_iff : ∀ z : Fin G.n, Eligible G st' z ↔ Eligible G st0 z := by
        intro z
        simp only [Eligible, hframe.wa_static "reach" (by simp), hframe.wa_static "settled" (by simp),
          hwa_agree "reach" (by simp), hwa_agree "settled" (by simp)]
      have hitem_eq' : ∀ i, st'.wa "item" i =
          if i = u_old then st0.w "NONE" else if i = w then v.val else st0.wa "item" i := by
        intro i
        rw [hitem' i, hu_pos_eq, hnone_eq, hv_dec, hwa_agree "item" (by simp) i]
      have hkey_eq' : ∀ i, st'.va "key" i = if i = w then k else st0.va "key" i := by
        intro i; rw [hkey' i, hk_dec, hkey_agree i]
      have hrank_eq' : ∀ i, st'.wa "rank" i =
          if i = w then st0.wa "rank" u_old - 2 else st0.wa "rank" i := by
        intro i; rw [hrank' i, hu_pos_eq, hwa_agree "rank" (by simp) u_old, hwa_agree "rank" (by simp) i]
      have hchild_eq' : ∀ i, st'.wa "child" i =
          if i = w then st0.wa "next" c2.root else st0.wa "child" i := by
        intro i; rw [hchild' i, hc2_st, hwa_agree "next" (by simp) c2.root, hwa_agree "child" (by simp) i]
      have hnext_eq' : ∀ i, st'.wa "next" i =
          if i = c2.root then st0.w "NONE" else if i = w then st0.w "NONE" else st0.wa "next" i := by
        intro i; rw [hnext' i, hc2_st, hnone_eq, hwa_agree "next" (by simp) i]
      have hpos_eq' : ∀ i, st'.wa "pos" i = if i = v.val then w else st0.wa "pos" i := by
        intro i; rw [hpos' i, hv_dec, hwa_agree "pos" (by simp) i]
      let st_mid := (st0.storeW "item" u_old (st0.w "NONE")).storeW "next" c2.root (st0.w "NONE")
      let F' : List HTree := (pre ++ t0' :: post) ++ [.node w tail]
      have hperm_F' : (forestNodes F').Perm (w :: forestNodes F) := by
        have h1 : forestNodes F' =
            (pre.flatMap HTree.nodes ++ (t0'.nodes ++ post.flatMap HTree.nodes)) ++
            (w :: tail.flatMap HTree.nodes) := by
          simp [F', forestNodes, HTree.nodes, List.flatMap_append, List.flatMap_cons]
        have h2 : forestNodes F =
            pre.flatMap HTree.nodes ++ (t0.nodes ++ post.flatMap HTree.nodes) := by
          rw [hF_eq]; simp [forestNodes, List.flatMap_append, List.flatMap_cons]
        rw [h1, h2]
        have hp1 : List.Perm
            ((pre.flatMap HTree.nodes ++ (t0'.nodes ++ post.flatMap HTree.nodes)) ++
              (w :: tail.flatMap HTree.nodes))
            (w :: ((pre.flatMap HTree.nodes ++ (t0'.nodes ++ post.flatMap HTree.nodes)) ++
              tail.flatMap HTree.nodes)) :=
          List.perm_middle
        have hp2 : List.Perm
            ((pre.flatMap HTree.nodes ++ (t0'.nodes ++ post.flatMap HTree.nodes)) ++
              tail.flatMap HTree.nodes)
            (pre.flatMap HTree.nodes ++ (t0.nodes ++ post.flatMap HTree.nodes)) := by
          have ha : (pre.flatMap HTree.nodes ++ (t0'.nodes ++ post.flatMap HTree.nodes)) ++
              tail.flatMap HTree.nodes =
              pre.flatMap HTree.nodes ++ (t0'.nodes ++ (post.flatMap HTree.nodes ++ tail.flatMap HTree.nodes)) := by
            simp [List.append_assoc]
          have hb : pre.flatMap HTree.nodes ++ (t0'.nodes ++ (tail.flatMap HTree.nodes ++ post.flatMap HTree.nodes)) =
              pre.flatMap HTree.nodes ++ ((t0'.nodes ++ tail.flatMap HTree.nodes) ++ post.flatMap HTree.nodes) := by
            simp [List.append_assoc]
          rw [ha]
          exact (List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)).trans
            (hb ▸ List.Perm.append_left _ (List.Perm.append_right _ hperm_t0))
        exact hp1.trans (List.Perm.cons w hp2)
      have hnd_t0'_tail : (t0'.nodes ++ tail.flatMap HTree.nodes).Nodup :=
        (hperm_t0.nodup_iff).mpr ht0_nd
      have hnd_t0' : t0'.nodes.Nodup := (List.nodup_append.mp hnd_t0'_tail).1
      have hnd_tail : (tail.flatMap HTree.nodes).Nodup := (List.nodup_append.mp hnd_t0'_tail).2.1
      have hc2_in_t0 : c2.root ∈ t0.nodes := hperm_t0.subset (List.mem_append_left _ hc2_in_t0')
      have hst'_eq_mid_lt : ∀ x, x < w →
          st'.wa "isRoot" x = st_mid.wa "isRoot" x ∧
          st'.wa "item" x = st_mid.wa "item" x ∧
          st'.va "key" x = st_mid.va "key" x ∧
          st'.wa "rank" x = st_mid.wa "rank" x ∧
          st'.wa "child" x = st_mid.wa "child" x ∧
          st'.wa "next" x = st_mid.wa "next" x := by
        intro x hx
        have hne : x ≠ w := Nat.ne_of_lt hx
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hisRoot', ite_eq_right hne, hwa_agree "isRoot" (by simp)]; rfl
        · rw [hitem_eq', ite_eq_right hne]
          by_cases hxu : x = u_old <;> simp [st_mid, State.storeW, hxu]
        · rw [hkey_eq', ite_eq_right hne]; rfl
        · rw [hrank_eq', ite_eq_right hne]; rfl
        · rw [hchild_eq', ite_eq_right hne]; rfl
        · rw [hnext_eq', ite_eq_right hne]
          by_cases hxc : x = c2.root <;> simp [st_mid, State.storeW, hxc]
      have ht0'_nodes_lt : ∀ x ∈ t0'.nodes, x < w := fun x hx =>
        hfn_lt x (List.mem_flatMap.mpr ⟨t0, ht0_mem, hperm_t0.subset (List.mem_append_left _ hx)⟩)
      have htail_nodes_lt : ∀ c ∈ tail, ∀ x ∈ c.nodes, x < w := fun c hc x hx =>
        hfn_lt x (List.mem_flatMap.mpr ⟨t0, ht0_mem,
          hperm_t0.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hx⟩))⟩)
      have hvalid_t0' : HTree.Valid st' true t0' :=
        ht0'_valid.congr hnd_t0' hnone' (by dsimp only [State.storeW]; rw [hnf', hnf_eq]; omega)
          (fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).1)
          (fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.1)
          (fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.2.1)
          (fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.2.2.1)
          (fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.2.2.2.1)
          (fun x hx _ => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.2.2.2.2)
      have hvalid_other : ∀ t ∈ pre ++ post, HTree.Valid st' true t := by
        intro t ht
        have ht_mem := hmem_other t ht
        have hnd_t : t.nodes.Nodup := (List.nodup_flatMap.mp hi0.nodup).1 t ht_mem
        have hne_w : ∀ x ∈ t.nodes, x ≠ w := fun x hx => hfn_ne x (List.mem_flatMap.mpr ⟨t, ht_mem, hx⟩)
        have hne_u : ∀ x ∈ t.nodes, x ≠ u_old := fun x hx h => hdisj_t0 t ht x hx (h ▸ hu_in_t0)
        have hne_c2 : ∀ x ∈ t.nodes, x ≠ c2.root := fun x hx h => hdisj_t0 t ht x hx (h ▸ hc2_in_t0)
        exact (hi0.trees_valid t ht_mem).congr hnd_t hnone' (by rw [hnf', hnf_eq]; omega)
          (fun x hx => by rw [hisRoot', ite_eq_right (hne_w x hx), hwa_agree "isRoot" (by simp)])
          (fun x hx => by rw [hitem_eq', ite_eq_right (hne_u x hx), ite_eq_right (hne_w x hx)])
          (fun x hx => by rw [hkey_eq', ite_eq_right (hne_w x hx)])
          (fun x hx => by rw [hrank_eq', ite_eq_right (hne_w x hx)])
          (fun x hx => by rw [hchild_eq', ite_eq_right (hne_w x hx)])
          (fun x hx _ => by rw [hnext_eq', ite_eq_right (hne_c2 x hx), ite_eq_right (hne_w x hx)])
      have hvalid_new : HTree.Valid st' true (.node w tail) := by
        simp only [HTree.Valid]
        refine ⟨by rw [hnf']; omega, by rw [hisRoot', ite_eq_left rfl]; rfl, ?_, ?_, ?_, ?_⟩
        · rw [hchild_eq', ite_eq_left rfl]
          refine htail_cl.congr hnone' (by rw [hnf', hnf_eq]; omega) ?_
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨c, hc, rfl⟩ := hx
          have hne_c2 : c.root ≠ c2.root := fun h =>
            hc2_not_tail (h ▸ List.mem_flatMap.mpr ⟨c, hc, c.root_mem_nodes⟩)
          have hne_w : c.root ≠ w := Nat.ne_of_lt (htail_nodes_lt c hc c.root c.root_mem_nodes)
          rw [hnext_eq', ite_eq_right hne_c2, ite_eq_right hne_w]
        · intro c hc
          have hne_w : c.root ≠ w := Nat.ne_of_lt (htail_nodes_lt c hc c.root c.root_mem_nodes)
          rw [hkey_eq', ite_eq_left rfl, hkey_eq', ite_eq_right hne_w]
          exact hk_le_key0.trans (htail_k c hc)
        · have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
          have hitem_w : st'.wa "item" w = v.val := by rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
          rw [hitem_w, ite_eq_left hv_ne_none, hrank_eq', ite_eq_left rfl]
          have hmap : tail.map (fun c => st'.wa "rank" c.root) =
              tail.map (fun c => st0.wa "rank" c.root) := by
            refine List.map_congr_left fun c hc => ?_
            have hne_w : c.root ≠ w := Nat.ne_of_lt (htail_nodes_lt c hc c.root c.root_mem_nodes)
            rw [hrank_eq', ite_eq_right hne_w]
          rw [hmap]
          exact htail_rk
        · intro c hc
          have hnd_c : c.nodes.Nodup := (List.nodup_flatMap.mp hnd_tail).1 c hc
          exact (htail_valid c hc).congr hnd_c hnone' (by dsimp only [State.storeW]; rw [hnf', hnf_eq]; omega)
            (fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).1)
            (fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.1)
            (fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.2.1)
            (fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.2.2.1)
            (fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.2.2.2.1)
            (fun x hx _ => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.2.2.2.2)
      have hlen_main : (pre ++ t0' :: post).length = F.length := by
        rw [hF_eq]; simp
      have hroot_main : ∀ (i : ℕ) (hi : i < (pre ++ t0' :: post).length),
          (pre ++ t0' :: post)[i].root = (F[i]'(hlen_main ▸ hi)).root := by
        intro i hi
        have hmap : (pre ++ t0' :: post).map HTree.root = F.map HTree.root := by
          rw [hF_eq]; simp [ht0'_root]
        have hget := congrArg (fun ls => ls[i]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (hlen_main ▸ hi), Option.map_some, Option.some.injEq] at hget
        exact hget
      have hhi' : HeapInv G st' F' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hnf']; omega
        · rw [hrl', hrl_eq, hi0.rootsLen_eq]
          simp only [F', List.length_append, List.length_singleton, hlen_main]
        · intro i hi
          have hi' : i < (pre ++ t0' :: post).length + 1 := by
            simpa only [F', List.length_append, List.length_singleton] using hi
          by_cases hlt : i < (pre ++ t0' :: post).length
          · have hltF : i < F.length := hlen_main ▸ hlt
            have hne_rl : i ≠ st.w "rootsLen" := by rw [hrl_eq, hi0.rootsLen_eq]; omega
            rw [hroots', ite_eq_right hne_rl, hwa_agree "roots" (by simp), hi0.roots_eq i hltF]
            simp only [F', List.getElem_append_left hlt]
            exact (hroot_main i hlt).symm
          · have hi_eq : i = (pre ++ t0' :: post).length := by omega
            have heq_rl : i = st.w "rootsLen" := by rw [hi_eq, hlen_main, hrl_eq, hi0.rootsLen_eq]
            rw [hroots', ite_eq_left heq_rl]
            simp [F', hi_eq, w]
        · intro t ht
          simp only [F', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (hpre | rfl | hpost) | rfl
          · exact hvalid_other t (List.mem_append_left _ hpre)
          · exact hvalid_t0'
          · exact hvalid_other t (List.mem_append_right _ hpost)
          · exact hvalid_new
        · intro t ht
          simp only [F', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (hpre | ht_eq | hpost) | ht_eq
          · have ht_mem := hmem_other t (List.mem_append_left _ hpre)
            have hne_w : t.root ≠ w := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, ht_mem, t.root_mem_nodes⟩)
            have hne_u : t.root ≠ u_old := fun h =>
              hdisj_t0 t (List.mem_append_left _ hpre) t.root t.root_mem_nodes (h ▸ hu_in_t0)
            rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w, hnone']
            exact hi0.roots_full t ht_mem
          · rw [ht_eq]
            have hne_w : t0'.root ≠ w := by
              rw [ht0'_root]; exact hfn_ne t0.root (List.mem_flatMap.mpr ⟨t0, ht0_mem, t0.root_mem_nodes⟩)
            have hne_u : t0'.root ≠ u_old := by rw [ht0'_root]; exact Ne.symm hu_root
            rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w, hnone', ht0'_root]
            exact hi0.roots_full t0 ht0_mem
          · have ht_mem := hmem_other t (List.mem_append_right _ hpost)
            have hne_w : t.root ≠ w := hfn_ne t.root (List.mem_flatMap.mpr ⟨t, ht_mem, t.root_mem_nodes⟩)
            have hne_u : t.root ≠ u_old := fun h =>
              hdisj_t0 t (List.mem_append_right _ hpost) t.root t.root_mem_nodes (h ▸ hu_in_t0)
            rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w, hnone']
            exact hi0.roots_full t ht_mem
          · rw [ht_eq]
            have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            rw [HTree.root_node, hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            exact hv_ne_none
        · rw [hperm_F'.nodup_iff]
          exact List.nodup_cons.mpr ⟨fun hw_in => hfn_ne w hw_in rfl, hi0.nodup⟩
        · intro i hi; rw [hA', hwa_agree "A" (by simp), hnone']; exact hi0.A_empty i (hmrc' ▸ hi)
        · intro x hx
          rw [hperm_F'.mem_iff, List.mem_cons] at hx
          rcases hx with rfl | hxF
          · have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            refine Or.inr ⟨v, ?_, (helig_iff v).mpr hv_elig, ?_, ?_⟩
            · rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            · rw [hpos_eq', ite_eq_left rfl]
            · rw [hkey_eq', ite_eq_left rfl, hframe.va_static "dist" (by simp) v.val, hv_dist]
          · by_cases hxu : x = u_old
            · subst hxu; rw [hitem_eq', ite_eq_left rfl, hnone']; exact Or.inl rfl
            · have hne_w : x ≠ w := hfn_ne x hxF
              rw [hitem_eq', ite_eq_right hxu, ite_eq_right hne_w, hnone']
              rcases hi0.node_item x hxF with hhol | ⟨z, hzitem, hzelig, hzpos, hzkey⟩
              · exact Or.inl hhol
              · have hzv : z ≠ v := fun heq => hxu (hzpos.symm.trans (heq ▸ rfl))
                refine Or.inr ⟨z, hzitem, (helig_iff z).mpr hzelig, ?_, ?_⟩
                · rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hzpos]
                · rw [hkey_eq', ite_eq_right hne_w, hzkey,
                    hframe.va_static "dist" (by simp) z.val, hother z hzv]
        · intro z hz
          by_cases hzv : z = v
          · subst hzv
            have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
            rw [hpos_eq', ite_eq_left rfl, hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl]
            exact ⟨hperm_F'.mem_iff.mpr (List.mem_cons_self ..), rfl⟩
          · have hz0 : Eligible G st0 z := (helig_iff z).mp hz
            obtain ⟨hpmem, hpitem⟩ := hi0.elig_pos z hz0
            have hp_ne_w : st0.wa "pos" z.val ≠ w := hfn_ne _ hpmem
            have hp_ne_u : st0.wa "pos" z.val ≠ u_old := fun heq =>
              hzv (Fin.ext (hpitem.symm.trans (heq ▸ hu_item0)))
            rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hitem_eq',
              ite_eq_right hp_ne_u, ite_eq_right hp_ne_w, hpitem]
            exact ⟨hperm_F'.mem_iff.mpr (List.mem_cons_of_mem w hpmem), rfl⟩
        · intro z hz
          have hzv : z ≠ v := fun heq => hz ((helig_iff z).mpr (heq ▸ hv_elig))
          rw [hpos_eq', ite_eq_right (fun h => hzv (Fin.ext h)), hnone']
          exact hi0.not_elig_pos z (fun h => hz ((helig_iff z).mpr h))
        · refine Or.inr ?_
          have hroot_corresp_fwd : ∀ t ∈ F, ∃ t' ∈ pre ++ t0' :: post, t'.root = t.root := by
            intro t ht; rw [hF_eq] at ht; simp only [List.mem_append, List.mem_cons] at ht
            rcases ht with hpre | rfl | hpost
            · exact ⟨t, by simp [hpre], rfl⟩
            · exact ⟨t0', by simp, ht0'_root⟩
            · exact ⟨t, by simp [hpost], rfl⟩
          have hroot_corresp_bwd : ∀ t' ∈ pre ++ t0' :: post, ∃ t ∈ F, t.root = t'.root := by
            intro t' ht'; simp only [List.mem_append, List.mem_cons] at ht'
            rcases ht' with hpre | rfl | hpost
            · exact ⟨t', hmem_other t' (List.mem_append_left _ hpre), rfl⟩
            · exact ⟨t0, ht0_mem, ht0'_root.symm⟩
            · exact ⟨t', hmem_other t' (List.mem_append_right _ hpost), rfl⟩
          have hkey_main : ∀ t' ∈ pre ++ t0' :: post, st'.va "key" t'.root = st0.va "key" t'.root := by
            intro t' ht'
            obtain ⟨t, htF, hrt⟩ := hroot_corresp_bwd t' ht'
            have hne : t'.root ≠ w := hrt ▸ hfn_ne t.root (List.mem_flatMap.mpr ⟨t, htF, t.root_mem_nodes⟩)
            rw [hkey_eq', ite_eq_right hne]
          have hmin'_eq : st'.w "minIdx" =
              if k ≤ st0.va "key" tmin.root then w else tmin.root := by
            rw [hmin', hk_dec, hkey_agree, hmin_eq, hroot_min]
          by_cases hkle : k ≤ st0.va "key" tmin.root
          · refine ⟨.node w tail, by simp [F'], ?_, ?_⟩
            · rw [HTree.root_node, hmin'_eq, ite_eq_left hkle]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'm | ht'new
              · rw [HTree.root_node, hkey_eq', ite_eq_left rfl, hkey_main t' ht'm]
                obtain ⟨t, htF, hrt⟩ := hroot_corresp_bwd t' ht'm
                rw [← hrt]
                exact hkle.trans (hmin_all t htF)
              · simp only [List.mem_singleton] at ht'new; subst ht'new; exact le_rfl
          · obtain ⟨tmin', htmin'_m, htmin'_root⟩ := hroot_corresp_fwd tmin htmin_mem
            refine ⟨tmin', List.mem_append_left _ htmin'_m, ?_, ?_⟩
            · rw [htmin'_root, hmin'_eq, ite_eq_right hkle]
            · intro t' ht'
              rcases List.mem_append.mp ht' with ht'm | ht'new
              · rw [hkey_main tmin' htmin'_m, hkey_main t' ht'm, htmin'_root]
                obtain ⟨t, htF, hrt⟩ := hroot_corresp_bwd t' ht'm
                rw [← hrt]
                exact hmin_all t htF
              · simp only [List.mem_singleton] at ht'new; subst ht'new
                rw [HTree.root_node, hkey_main tmin' htmin'_m, htmin'_root, hkey_eq', ite_eq_left rfl]
                exact le_of_not_ge hkle
      have hdeg_le : F'.length + forestHollowDeg st' F' ≤ F.length + forestHollowDeg st0 F + 3 := by
        have hdeg_other : ∀ t ∈ pre ++ post, HTree.hollowDeg st' t = HTree.hollowDeg st0 t := by
          intro t ht
          have ht_mem := hmem_other t ht
          refine HTree.hollowDeg_congr hnone' fun x hx => ?_
          have hne_w : x ≠ w := hfn_ne x (List.mem_flatMap.mpr ⟨t, ht_mem, hx⟩)
          have hne_u : x ≠ u_old := fun h => hdisj_t0 t ht x hx (h ▸ hu_in_t0)
          rw [hitem_eq', ite_eq_right hne_u, ite_eq_right hne_w]
        have hdeg_t0'_eq : HTree.hollowDeg st' t0' = HTree.hollowDeg st_mid t0' :=
          HTree.hollowDeg_congr hnone' fun x hx => (hst'_eq_mid_lt x (ht0'_nodes_lt x hx)).2.1
        have hdeg_tail_eq : tail.map (HTree.hollowDeg st') = tail.map (HTree.hollowDeg st_mid) :=
          List.map_congr_left fun c hc =>
            HTree.hollowDeg_congr hnone' fun x hx => (hst'_eq_mid_lt x (htail_nodes_lt c hc x hx)).2.1
        have hdeg_new : HTree.hollowDeg st' (.node w tail) = (tail.map (HTree.hollowDeg st_mid)).sum := by
          have hne_uw : w ≠ u_old := Nat.ne_of_gt (hw_eq ▸ hu_lt_nf)
          simp only [HTree.hollowDeg, hdeg_tail_eq]
          rw [hitem_eq', ite_eq_right hne_uw, ite_eq_left rfl, ite_eq_right hv_ne_none, zero_add]
        have hpre_eq : pre.map (HTree.hollowDeg st') = pre.map (HTree.hollowDeg st0) :=
          List.map_congr_left fun t ht => hdeg_other t (List.mem_append_left _ ht)
        have hpost_eq : post.map (HTree.hollowDeg st') = post.map (HTree.hollowDeg st0) :=
          List.map_congr_left fun t ht => hdeg_other t (List.mem_append_right _ ht)
        have hF'_len : F'.length = F.length + 1 := by
          simp only [F', List.length_append, List.length_singleton, hlen_main]
        have hF'_deg : forestHollowDeg st' F' =
            (pre.map (HTree.hollowDeg st0)).sum + HTree.hollowDeg st_mid t0' +
            (post.map (HTree.hollowDeg st0)).sum + (tail.map (HTree.hollowDeg st_mid)).sum := by
          simp only [F', forestHollowDeg, List.map_append, List.map_cons, List.map_nil,
            List.sum_append, List.sum_cons, List.sum_nil, hpre_eq, hpost_eq, hdeg_t0'_eq, hdeg_new]
          omega
        have hF_deg : forestHollowDeg st0 F =
            (pre.map (HTree.hollowDeg st0)).sum + HTree.hollowDeg st0 t0 +
            (post.map (HTree.hollowDeg st0)).sum := by
          rw [hF_eq]
          simp only [forestHollowDeg, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        have hdeg_t0' : HTree.hollowDeg st_mid t0' + (tail.map (HTree.hollowDeg st_mid)).sum =
            HTree.hollowDeg st0 t0 + 2 := hdeg_t0
        omega
      exact ⟨st', F', hrun, gm', hhi', by omega, hdeg_le, hcost, hframe⟩

end HollowSSSP
