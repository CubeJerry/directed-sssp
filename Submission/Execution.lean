import Submission.Machine

/-!
Big-step execution combinators (`Runs`) and frame/evaluation lemmas for `Frontier.RAM`.
-/

namespace HollowSSSP

open Frontier Frontier.RAM
open scoped NNReal

abbrev Memory := State ℝ≥0

/-- `Runs stmt before after` means `stmt` terminates under `realOps` from `before` yielding `after`. -/
def Runs (stmt : Stmt) (before after : Memory) : Prop :=
  ∃ fuel, exec realOps fuel stmt before = some after

namespace Runs

theorem skip (s : Memory) : Runs .skip s (s.charge 1) :=
  ⟨1, rfl⟩

theorem wset {s : Memory} {x : String} {e : WExpr} {a : ℕ}
    (h : evalW s e = some a) : Runs (.wset x e) s ((s.setW x a).charge 1) :=
  ⟨1, by simp [exec, h]⟩

theorem vset {s : Memory} {x : String} {e : VExpr} {a : ℝ≥0}
    (h : evalV realOps s e = some a) : Runs (.vset x e) s ((s.setV x a).charge 1) :=
  ⟨1, by simp [exec, h, Option.bind]⟩

theorem vle {s : Memory} {x : String} {a b : VExpr} {p q : ℝ≥0}
    (ha : evalV realOps s a = some p) (hb : evalV realOps s b = some q)
    (hc : 1 < s.cap) :
    Runs (.vle x a b) s ((s.setW x (if p ≤ q then 1 else 0)).charge 1) := by
  have h0 : 0 < s.cap := by omega
  refine ⟨1, ?_⟩
  simp only [exec, ha, hb, bind, pure, Option.bind_some]
  by_cases h : p ≤ q <;> simp [realOps, fit, h, hc, h0, Option.bind]

theorem wstore {s : Memory} {arr : String} {i e : WExpr} {j a : ℕ}
    (hi : evalW s i = some j) (he : evalW s e = some a) (hb : j < s.wlen arr) :
    Runs (.wstore arr i e) s ((s.storeW arr j a).charge 1) :=
  ⟨1, by simp [exec, hi, he, hb]⟩

theorem vstore {s : Memory} {arr : String} {i : WExpr} {e : VExpr} {j : ℕ} {a : ℝ≥0}
    (hi : evalW s i = some j) (he : evalV realOps s e = some a) (hb : j < s.vlen arr) :
    Runs (.vstore arr i e) s ((s.storeV arr j a).charge 1) :=
  ⟨1, by simp [exec, hi, he, hb, Option.bind]⟩

theorem walloc {s : Memory} {arr : String} {e : WExpr} {k : ℕ}
    (he : evalW s e = some k) :
    Runs (.walloc arr e) s ((s.allocW arr k).charge (k + 1)) :=
  ⟨1, by simp [exec, he]⟩

theorem valloc {s : Memory} {arr : String} {e : WExpr} {k : ℕ}
    (he : evalW s e = some k) :
    Runs (.valloc arr e) s ((s.allocV arr k 0).charge (k + 1)) :=
  ⟨1, by simp [exec, he, realOps]⟩

theorem seq {a b : Stmt} {s r t : Memory}
    (ha : Runs a s r) (hb : Runs b r t) : Runs (.seq a b) s t := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨max u v + 1, ?_⟩
  rw [exec_seq, exec_mono _ hu (le_max_left ..), Option.bind_some,
    exec_mono _ hv (le_max_right ..)]

theorem ite {c : WExpr} {a b : Stmt} {s t : Memory} {k : ℕ}
    (hc : evalW s c = some k)
    (h : Runs (if k ≠ 0 then a else b) (s.charge 1) t) :
    Runs (.ite c a b) s t := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + 1, ?_⟩
  rw [exec_ite, hc, Option.bind_some]
  split <;> rename_i hk <;> simpa [hk] using hf

theorem ite_true {c : WExpr} {a b : Stmt} {s t : Memory} {k : ℕ}
    (hc : evalW s c = some k) (hk : k ≠ 0) (h : Runs a (s.charge 1) t) :
    Runs (.ite c a b) s t :=
  ite hc (by simpa [hk] using h)

theorem ite_false {c : WExpr} {a b : Stmt} {s t : Memory}
    (hc : evalW s c = some 0) (h : Runs b (s.charge 1) t) :
    Runs (.ite c a b) s t :=
  ite hc (by simpa using h)

theorem while_stop {c : WExpr} {b : Stmt} {s : Memory}
    (hc : evalW s c = some 0) : Runs (.while c b) s (s.charge 1) :=
  ⟨1, by simp [exec_while, hc]⟩

theorem while_step {c : WExpr} {b : Stmt} {s r t : Memory} {k : ℕ}
    (hc : evalW s c = some k) (hk : k ≠ 0)
    (hbody : Runs b (s.charge 1) r) (hnext : Runs (.while c b) r t) :
    Runs (.while c b) s t := by
  obtain ⟨u, hu⟩ := hbody
  obtain ⟨v, hv⟩ := hnext
  refine ⟨max u v + 1, ?_⟩
  rw [exec_while, hc, Option.bind_some, ite_eq_left hk,
    exec_mono _ hu (le_max_left ..), Option.bind_some,
    exec_mono _ hv (le_max_right ..)]

/-- Strong-induction while loop rule with decreasing measure `m : Memory → ℕ`. -/
theorem while_strong {c : WExpr} {b : Stmt} {Inv : Memory → Prop} {Post : Memory → Memory → Prop}
    (meas : Memory → ℕ)
    (hstop : ∀ s, Inv s → evalW s c = some 0 → Post s (s.charge 1))
    (hstep : ∀ s, Inv s →
      (evalW s c = some 0) ∨
      (∃ k r, evalW s c = some k ∧ k ≠ 0 ∧ Runs b (s.charge 1) r ∧ Inv r ∧ meas r < meas s ∧
        ∀ t, Post r t → Post s t))
    {s : Memory} (hs : Inv s) :
    ∃ t, Runs (.while c b) s t ∧ Post s t := by
  suffices ∀ n s, Inv s → meas s ≤ n → ∃ t, Runs (.while c b) s t ∧ Post s t from
    this (meas s) s hs le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs hm
    rcases hstep s hs with h0 | ⟨_, _, _, _, _, _, hlt, _⟩
    · exact ⟨s.charge 1, while_stop h0, hstop s hs h0⟩
    · omega
  | succ n ih =>
    intro s hs hm
    rcases hstep s hs with h0 | ⟨k, r, hk, hne, hb, hr, hlt, hpost⟩
    · exact ⟨s.charge 1, while_stop h0, hstop s hs h0⟩
    · obtain ⟨t, ht, hp⟩ := ih r hr (by omega)
      exact ⟨t, while_step hk hne hb ht, hpost t hp⟩

/-- Counted while loop rule (exact number of remaining iterations `k`). -/
theorem while_counted {c : WExpr} {b : Stmt} {I : ℕ → Memory → Prop}
    (hexit : ∀ s, I 0 s → evalW s c = some 0)
    (hstep : ∀ k s, I (k + 1) s →
      ∃ q r, evalW s c = some q ∧ q ≠ 0 ∧ Runs b (s.charge 1) r ∧ I k r)
    {k : ℕ} {s : Memory} (hs : I k s) :
    ∃ r, Runs (.while c b) s (r.charge 1) ∧ I 0 r := by
  induction k generalizing s with
  | zero => exact ⟨s, while_stop (hexit s hs), hs⟩
  | succ k ih =>
    obtain ⟨q, r, hq, hne, hb, hr⟩ := hstep k s hs
    obtain ⟨t, hloop, ht⟩ := ih hr
    exact ⟨t, while_step hq hne hb hloop, ht⟩

end Runs

/-! ### Simple `evalW` / `evalV` helper lemmas -/

@[simp] theorem evalW_var (s : Memory) (x : String) :
    evalW s (.var x) = some (s.w x) := rfl

theorem evalW_lit {s : Memory} {a : ℕ} (h : a < s.cap) :
    evalW s (.lit a) = some a := by
  simp [evalW, fit, h]

theorem evalW_add {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) (hc : a + b < s.cap) :
    evalW s (.add e₁ e₂) = some (a + b) := by
  simp [evalW, h₁, h₂, fit, hc]

theorem evalW_sub {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) :
    evalW s (.sub e₁ e₂) = some (a - b) := by
  simp [evalW, h₁, h₂]

theorem evalW_mul {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) (hc : a * b < s.cap) :
    evalW s (.mul e₁ e₂) = some (a * b) := by
  simp [evalW, h₁, h₂, fit, hc]

theorem evalW_div {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) (hb : b ≠ 0) :
    evalW s (.div e₁ e₂) = some (a / b) := by
  simp [evalW, h₁, h₂, hb]

theorem evalW_lt {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) (hc : 1 < s.cap) :
    evalW s (.lt e₁ e₂) = some (if a < b then 1 else 0) := by
  have h0 : 0 < s.cap := by omega
  by_cases h : a < b <;> simp [evalW, h₁, h₂, fit, h, hc, h0]

theorem evalW_eq {s : Memory} {e₁ e₂ : WExpr} {a b : ℕ}
    (h₁ : evalW s e₁ = some a) (h₂ : evalW s e₂ = some b) (hc : 1 < s.cap) :
    evalW s (.eq e₁ e₂) = some (if a = b then 1 else 0) := by
  have h0 : 0 < s.cap := by omega
  by_cases h : a = b <;> simp [evalW, h₁, h₂, fit, h, hc, h0]

theorem evalW_load {s : Memory} {arr : String} {e : WExpr} {i : ℕ}
    (h : evalW s e = some i) (hb : i < s.wlen arr) :
    evalW s (.load arr e) = some (s.wa arr i) := by
  simp [evalW, h, hb]

@[simp] theorem evalV_zero (s : Memory) :
    evalV realOps s .zero = some 0 := rfl

@[simp] theorem evalV_var (s : Memory) (x : String) :
    evalV realOps s (.var x) = some (s.v x) := rfl

theorem evalV_add {s : Memory} {e₁ e₂ : VExpr} {a b : ℝ≥0}
    (h₁ : evalV realOps s e₁ = some a) (h₂ : evalV realOps s e₂ = some b) :
    evalV realOps s (.add e₁ e₂) = some (a + b) := by
  simp only [evalV, bind, pure, h₁, h₂, Option.bind_some]; rfl

theorem evalV_load {s : Memory} {arr : String} {e : WExpr} {i : ℕ}
    (h : evalW s e = some i) (hb : i < s.vlen arr) :
    evalV realOps s (.load arr e) = some (s.va arr i) := by
  simp only [evalV, bind, pure, h, Option.bind_some, hb, ↓reduceIte]

/-! ### Frame lemmas (unchanged `cap`, registers, arrays) -/

theorem Runs.cap_eq {c : Stmt} {s t : Memory} (hr : Runs c s t) : t.cap = s.cap := by
  obtain ⟨f, hf⟩ := hr
  induction f generalizing c s t with
  | zero => simp [exec] at hf
  | succ f ih =>
    cases c with
    | seq a b =>
      rw [exec_seq, Option.bind_eq_some_iff] at hf
      obtain ⟨r, h1, h2⟩ := hf
      exact (ih h2).trans (ih h1)
    | ite p a b =>
      rw [exec_ite, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf
      split at hv
      · exact (ih (s := s.charge 1) hv)
      · exact (ih (s := s.charge 1) hv)
    | «while» p b =>
      rw [exec_while, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf
      split at hv
      · rw [Option.bind_eq_some_iff] at hv
        obtain ⟨r, h1, h2⟩ := hv
        exact (ih h2).trans (ih (s := s.charge 1) h1)
      · cases Option.some.inj hv; rfl
    | call p =>
      rw [exec_call] at hf
      cases hp : s.procs[p]? with
      | none => rw [hp] at hf; simp at hf
      | some body =>
        rw [hp] at hf
        exact ih (s := s.enter) hf
    | skip => cases Option.some.inj hf; rfl
    | wset _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf; cases Option.some.inj hv; rfl
    | vset _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf; cases Option.some.inj hv; rfl
    | vle _ _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, _, _, _, _, hv⟩ := hf; cases Option.some.inj hv; rfl
    | wstore _ _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, _, _, hv⟩ := hf
      split at hv
      · cases Option.some.inj hv; rfl
      · simp at hv
    | vstore _ _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, _, _, hv⟩ := hf
      split at hv
      · cases Option.some.inj hv; rfl
      · simp at hv
    | walloc _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf; cases Option.some.inj hv; rfl
    | valloc _ _ =>
      simp only [exec, bind, pure, Option.bind_eq_some_iff] at hf
      obtain ⟨_, _, hv⟩ := hf; cases Option.some.inj hv; rfl

end HollowSSSP
