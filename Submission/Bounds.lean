import Submission.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Asymptotic bounds for Hollow Heap Dijkstra

This module translates an abstract Hollow Heap Dijkstra work budget
`n + m + k * (⌊log₂(n + m + 1)⌋ + 1)` into the Big O Speedrun `Bound` predicate:

1. `fallback_bound`: unconditional `O((n + 1)(m + 1))` fallback bound for any `n > 0`,
   `k ≤ n`, `k ≤ m + 1`.
2. `polylog_density_bound`: `O(n (log n)^b)` on `Sparse 1 b` graphs for any rational `b ≥ 1`.
3. `power_density_bound`: `O(n^a)` on `Sparse a 0` graphs for any rational `1 < a ≤ 2`.
4. `bound_of_exact_cost`: packages an exact RAM program whose cost is bounded by
   `C0 * hollowWorkBudget G.n G.m k` together with a density bound into `Bound a b a' b' c'`.
-/

namespace HollowSSSP

open BigOSpeedrun.DirectedSSSP

/-- Abstract Hollow Heap Dijkstra work budget for `n` vertices, `m` edges, and `k` settled vertices. -/
def hollowWorkBudget (n m k : ℕ) : ℝ :=
  (n : ℝ) + (m : ℝ) + (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1)

private lemma hollowWorkBudget_nonneg (n m k : ℕ) : 0 ≤ hollowWorkBudget n m k := by
  unfold hollowWorkBudget
  positivity

private lemma nat_log_two_le_real_log_div {x : ℕ} (hx : 0 < x) :
    (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
  have hpow : (2 : ℕ) ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
  have hpowR : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 x := by positivity
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 x) ≤ Real.log (x : ℝ) :=
    Real.log_le_log h2pos hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2).2 hlog

private lemma one_le_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog : Real.log (Real.exp 1) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Real.exp_pos 1) hexp
  simpa using hlog

theorem fallback_bound {n m k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hkm : k ≤ m + 1) :
    hollowWorkBudget n m k ≤ 5 * ((n : ℝ) + 1) * ((m : ℝ) + 1) := by
  have _ := hn
  unfold hollowWorkBudget
  have hlog_nat : Nat.log 2 (n + m + 1) + 1 ≤ n + m + 1 := by
    have hlt : Nat.log 2 (n + m + 1) < 2 ^ Nat.log 2 (n + m + 1) := Nat.lt_two_pow_self
    have hle : 2 ^ Nat.log 2 (n + m + 1) ≤ n + m + 1 :=
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero (n + m))
    omega
  have hlogR : (Nat.log 2 (n + m + 1) : ℝ) + 1 ≤ (n : ℝ) + (m : ℝ) + 1 := by
    exact_mod_cast hlog_nat
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hkmR : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_mul : (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1) ≤ (k : ℝ) * ((n : ℝ) + (m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlogR hk0
  have hkn_mul : (k : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hkmR hn0
  have hkm_mul : (k : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hknR (by linarith)
  nlinarith

theorem polylog_density_bound (b : ℚ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧
      ∀ {n m k : ℕ}, N ≤ n → k ≤ n → Sparse 1 b n m →
        hollowWorkBudget n m k ≤ C * Time 1 b 0 n := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 1 / (Real.log 2) ^ (b : ℝ)
  have hK_pos : 0 < K := by
    dsimp [K]
    positivity
  let B : ℕ := ⌊(b : ℝ)⌋₊ + 1
  have hb_le_B : (b : ℝ) ≤ (B : ℝ) := by
    dsimp [B]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one (b : ℝ))
  let L : ℝ := (Real.log (2 + K) + ((B + 1 : ℕ) : ℝ)) / Real.log 2
  have hL_pos : 0 < L := by
    dsimp [L]
    have hlog2K : 0 < Real.log (2 + K) := Real.log_pos (by linarith)
    have hB1 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    positivity
  refine ⟨2 + K + L, by linarith, 16, le_rfl, ?_⟩
  intro n m k hn hkn hsparse
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_sixteen_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hTime_eq : Time 1 b 0 n = (n : ℝ) * Real.log (n : ℝ) ^ (b : ℝ) := by
    unfold Time
    norm_num
  have hlog_pow_ge_one : 1 ≤ Real.log (n : ℝ) ^ (b : ℝ) :=
    Real.one_le_rpow hlogn_ge_one hb0
  have hlog_le_pow : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ (b : ℝ) := by
    calc
      Real.log (n : ℝ) = Real.log (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (n : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogn_ge_one hbR
  have hm_le : (m : ℝ) ≤ K * Time 1 b 0 n := by
    have hcap : (m : ℝ) ≤ Cap 1 b n := hsparse
    unfold Cap at hcap
    have h1 : ((1 : ℚ) : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hcap
    have hfloor : (⌊((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ)⌋₊ : ℝ) ≤
        ((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hnatlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      nat_log_two_le_real_log_div hn_pos
    have hrpow : ((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ) ≤
        (Real.log (n : ℝ) / Real.log 2) ^ (b : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnatlog hb0
    rw [Real.div_rpow (le_of_lt hlogn_pos) (le_of_lt hlog2_pos)] at hrpow
    have hbound : (⌊((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ)⌋₊ : ℝ) ≤
        K * Real.log (n : ℝ) ^ (b : ℝ) := by
      calc
        (⌊((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ)⌋₊ : ℝ)
            ≤ Real.log (n : ℝ) ^ (b : ℝ) / (Real.log 2) ^ (b : ℝ) := le_trans hfloor hrpow
        _ = K * Real.log (n : ℝ) ^ (b : ℝ) := by
          dsimp [K]
          ring
    rw [hTime_eq]
    calc
      (m : ℝ) ≤ (n : ℝ) * (⌊((Nat.log 2 n : ℕ) : ℝ) ^ (b : ℝ)⌋₊ : ℝ) := hcap
      _ ≤ (n : ℝ) * (K * Real.log (n : ℝ) ^ (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hnR_pos)
      _ = K * ((n : ℝ) * Real.log (n : ℝ) ^ (b : ℝ)) := by ring
  have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hnR_pos]
  have hlogpow_le_nB : Real.log (n : ℝ) ^ (b : ℝ) ≤ (n : ℝ) ^ B := by
    calc
      Real.log (n : ℝ) ^ (b : ℝ) ≤ (n : ℝ) ^ (b : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogn_pos) hlogn_le_n hb0
      _ ≤ (n : ℝ) ^ (B : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR_ge_one hb_le_B
      _ = (n : ℝ) ^ B := Real.rpow_natCast (n : ℝ) B
  have hsum_le : ((n + m + 1 : ℕ) : ℝ) ≤ (2 + K) * (n : ℝ) ^ (B + 1) := by
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (B + 1) := by
      calc
        (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (B + 1) := pow_le_pow_right₀ hnR_ge_one (Nat.succ_le_succ (Nat.zero_le B))
    have hone_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (B + 1) :=
      one_le_pow₀ hnR_ge_one
    have hm_le_pow : (m : ℝ) ≤ K * (n : ℝ) ^ (B + 1) := by
      rw [hTime_eq] at hm_le
      calc
        (m : ℝ) ≤ K * ((n : ℝ) * Real.log (n : ℝ) ^ (b : ℝ)) := hm_le
        _ ≤ K * ((n : ℝ) * (n : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogpow_le_nB (le_of_lt hnR_pos)) (le_of_lt hK_pos)
        _ = K * (n : ℝ) ^ (B + 1) := by ring
    push_cast
    linarith
  have hlog_nm1 : (Nat.log 2 (n + m + 1) : ℝ) ≤ L * Real.log (n : ℝ) := by
    have h1 : (Nat.log 2 (n + m + 1) : ℝ) ≤ Real.log ((n + m + 1 : ℕ) : ℝ) / Real.log 2 :=
      nat_log_two_le_real_log_div (Nat.succ_pos _)
    have hnm1_pos : (0 : ℝ) < ((n + m + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((n + m + 1 : ℕ) : ℝ) ≤ Real.log ((2 + K) * (n : ℝ) ^ (B + 1)) :=
      Real.log_le_log hnm1_pos hsum_le
    have h2K_pos : 0 < 2 + K := by linarith
    have hpow_pos : 0 < (n : ℝ) ^ (B + 1) := by positivity
    rw [Real.log_mul (ne_of_gt h2K_pos) (ne_of_gt hpow_pos), Real.log_pow] at h2
    have hlog2K_nonneg : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    have hlog2K_le : Real.log (2 + K) ≤ Real.log (2 + K) * Real.log (n : ℝ) := by
      nlinarith
    have h3 : Real.log ((n + m + 1 : ℕ) : ℝ) ≤
        (Real.log (2 + K) + ((B + 1 : ℕ) : ℝ)) * Real.log (n : ℝ) := by
      linarith
    calc
      (Nat.log 2 (n + m + 1) : ℝ)
          ≤ Real.log ((n + m + 1 : ℕ) : ℝ) / Real.log 2 := h1
      _ ≤ ((Real.log (2 + K) + ((B + 1 : ℕ) : ℝ)) * Real.log (n : ℝ)) / Real.log 2 :=
        div_le_div_of_nonneg_right h3 (le_of_lt hlog2_pos)
      _ = L * Real.log (n : ℝ) := by
        dsimp [L]
        ring
  have hterm_n : (n : ℝ) ≤ Time 1 b 0 n := by
    rw [hTime_eq]
    nlinarith
  have hterm_k : (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1) ≤ (L + 1) * Time 1 b 0 n := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hlog_add : (Nat.log 2 (n + m + 1) : ℝ) + 1 ≤ (L + 1) * Real.log (n : ℝ) := by
      linarith
    have hL1_nonneg : 0 ≤ L + 1 := by linarith
    rw [hTime_eq]
    calc
      (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1)
          ≤ (n : ℝ) * ((L + 1) * Real.log (n : ℝ)) :=
        mul_le_mul hknR hlog_add (by positivity) (le_of_lt hnR_pos)
      _ = (L + 1) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (L + 1) * ((n : ℝ) * Real.log (n : ℝ) ^ (b : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_le_pow (le_of_lt hnR_pos)) hL1_nonneg
  unfold hollowWorkBudget
  linarith

theorem power_density_bound (a : ℚ) (ha1 : 1 < a) (ha2 : a ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧
      ∀ {n m k : ℕ}, N ≤ n → k ≤ n → Sparse a 0 n m →
        hollowWorkBudget n m k ≤ C * Time a 0 0 n := by
  have ha1R : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ha2R : (a : ℝ) ≤ (2 : ℝ) := by exact_mod_cast ha2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let eps : ℝ := (a : ℝ) - 1
  have heps_pos : 0 < eps := by dsimp [eps]; linarith
  let M : ℝ := (3 / Real.log 2 + 1) / eps
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨2 + M, by linarith, 16, le_rfl, ?_⟩
  intro n m k hn hkn hsparse
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnR_ge_16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_ge_one : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_sixteen_le hn
  have hTime_eq : Time a 0 0 n = (n : ℝ) ^ (a : ℝ) := by
    unfold Time
    norm_num
  have hCap_eq : Cap a 0 n = (n : ℝ) ^ (a : ℝ) := by
    unfold Cap
    norm_num
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ (a : ℝ) := by
    simpa [Sparse, hCap_eq] using hsparse
  have hn_le_na : (n : ℝ) ≤ (n : ℝ) ^ (a : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR_ge_one (le_of_lt ha1R)
  have hna_le_n2 : (n : ℝ) ^ (a : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      (n : ℝ) ^ (a : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR_ge_one ha2R
      _ = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
  have hsum_le : ((n + m + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    push_cast
    have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := le_trans hm_le hna_le_n2
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_trans hn_le_na hna_le_n2
    nlinarith
  have hlog_nm1 : (Nat.log 2 (n + m + 1) : ℝ) + 1 ≤ (3 / Real.log 2 + 1) * Real.log (n : ℝ) := by
    have h1 : (Nat.log 2 (n + m + 1) : ℝ) ≤ Real.log ((n + m + 1 : ℕ) : ℝ) / Real.log 2 :=
      nat_log_two_le_real_log_div (Nat.succ_pos _)
    have hnm1_pos : (0 : ℝ) < ((n + m + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((n + m + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 3) :=
      Real.log_le_log hnm1_pos hsum_le
    rw [Real.log_pow] at h2
    have h3 : (Nat.log 2 (n + m + 1) : ℝ) ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
      calc
        (Nat.log 2 (n + m + 1) : ℝ)
            ≤ Real.log ((n + m + 1 : ℕ) : ℝ) / Real.log 2 := h1
        _ ≤ ((3 : ℕ) * Real.log (n : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right h2 (le_of_lt hlog2_pos)
        _ = (3 / Real.log 2) * Real.log (n : ℝ) := by push_cast; ring
    linarith
  have hlogn_le_neps : Real.log (n : ℝ) ≤ (n : ℝ) ^ eps / eps := by
    have hneps_pos : 0 < (n : ℝ) ^ eps := Real.rpow_pos_of_pos hnR_pos eps
    have h1 : Real.log ((n : ℝ) ^ eps) ≤ (n : ℝ) ^ eps - 1 :=
      Real.log_le_sub_one_of_pos hneps_pos
    rw [Real.log_rpow hnR_pos] at h1
    have h2 : eps * Real.log (n : ℝ) ≤ (n : ℝ) ^ eps := by linarith
    exact (le_div_iff₀ heps_pos).2 (by linarith)
  have hn_logn_le : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (a : ℝ) / eps := by
    have hprod : (n : ℝ) * (n : ℝ) ^ eps = (n : ℝ) ^ (a : ℝ) := by
      calc
        (n : ℝ) * (n : ℝ) ^ eps = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ eps := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + eps) := (Real.rpow_add hnR_pos 1 eps).symm
        _ = (n : ℝ) ^ (a : ℝ) := by dsimp [eps]; ring_nf
    calc
      (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ eps / eps) :=
        mul_le_mul_of_nonneg_left hlogn_le_neps (le_of_lt hnR_pos)
      _ = ((n : ℝ) * (n : ℝ) ^ eps) / eps := by ring
      _ = (n : ℝ) ^ (a : ℝ) / eps := by rw [hprod]
  have hterm_k : (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1) ≤ M * (n : ℝ) ^ (a : ℝ) := by
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hcoeff_nonneg : 0 ≤ 3 / Real.log 2 + 1 := by positivity
    calc
      (k : ℝ) * ((Nat.log 2 (n + m + 1) : ℝ) + 1)
          ≤ (n : ℝ) * ((3 / Real.log 2 + 1) * Real.log (n : ℝ)) :=
        mul_le_mul hknR hlog_nm1 (by positivity) (le_of_lt hnR_pos)
      _ = (3 / Real.log 2 + 1) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (3 / Real.log 2 + 1) * ((n : ℝ) ^ (a : ℝ) / eps) :=
        mul_le_mul_of_nonneg_left hn_logn_le hcoeff_nonneg
      _ = M * (n : ℝ) ^ (a : ℝ) := by
        dsimp [M]
        ring
  unfold hollowWorkBudget
  rw [hTime_eq]
  linarith

theorem bound_of_exact_cost {P : Frontier.RAM.Program}
    (hexact : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (G : Frontier.Graph) (s : Fin G.n),
      ∃ fuel r k, P.run fuel G s = some r ∧ r.Solves G s ∧
        k ≤ G.n ∧ k ≤ G.m + 1 ∧ (r.cost : ℝ) ≤ C0 * hollowWorkBudget G.n G.m k)
    {a b a' b' c' : ℚ}
    (hdens : ∃ C1 : ℝ, 0 < C1 ∧ ∃ N : ℕ, 16 ≤ N ∧
      ∀ {n m k : ℕ}, N ≤ n → k ≤ n → Sparse a b n m →
        hollowWorkBudget n m k ≤ C1 * Time a' b' c' n) :
    Bound a b a' b' c' := by
  obtain ⟨C0, hC0, hrun⟩ := hexact
  obtain ⟨C1, hC1, N, hN, hbudget⟩ := hdens
  refine ⟨P, ?_, max (C0 * C1) (5 * C0), ?_, N, hN, ?_, ?_⟩
  · intro G s
    obtain ⟨fuel, r, _, hPrun, hSolves, _, _, _⟩ := hrun G s
    exact ⟨fuel, r, hPrun, hSolves⟩
  · exact lt_of_lt_of_le (mul_pos hC0 hC1) (le_max_left _ _)
  · intro G s hGn hSparse
    obtain ⟨fuel, r, k, hPrun, hSolves, hkn, _, hcost⟩ := hrun G s
    refine ⟨fuel, r, hPrun, hSolves, ?_⟩
    have hb : hollowWorkBudget G.n G.m k ≤ C1 * Time a' b' c' G.n :=
      hbudget hGn hkn hSparse
    have hTime_nonneg : 0 ≤ Time a' b' c' G.n := by
      have h0 : 0 ≤ hollowWorkBudget G.n G.m k := hollowWorkBudget_nonneg G.n G.m k
      nlinarith
    calc
      (r.cost : ℝ) ≤ C0 * hollowWorkBudget G.n G.m k := hcost
      _ ≤ C0 * (C1 * Time a' b' c' G.n) := mul_le_mul_of_nonneg_left hb (le_of_lt hC0)
      _ = (C0 * C1) * Time a' b' c' G.n := by ring
      _ ≤ max (C0 * C1) (5 * C0) * Time a' b' c' G.n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hTime_nonneg
  · intro G s
    obtain ⟨fuel, r, k, hPrun, hSolves, hkn, hkm, hcost⟩ := hrun G s
    refine ⟨fuel, r, hPrun, hSolves, ?_⟩
    have hfb : hollowWorkBudget G.n G.m k ≤ 5 * ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1) :=
      fallback_bound (Fin.pos s) hkn hkm
    have hnm_nonneg : 0 ≤ ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1) := by positivity
    calc
      (r.cost : ℝ) ≤ C0 * hollowWorkBudget G.n G.m k := hcost
      _ ≤ C0 * (5 * ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfb (le_of_lt hC0)
      _ = (5 * C0) * (((G.n : ℝ) + 1) * ((G.m : ℝ) + 1)) := by ring
      _ ≤ max (C0 * C1) (5 * C0) * (((G.n : ℝ) + 1) * ((G.m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnm_nonneg
      _ = max (C0 * C1) (5 * C0) * ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1) := by ring

end HollowSSSP
