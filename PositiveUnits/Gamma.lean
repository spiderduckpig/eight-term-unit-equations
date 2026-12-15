module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import UnitDistance.Sqrt241.Numerics.RatLog

/-!
# A rational lower bound on log Γ(1/8)

Use the lower Bohr–Mollerup polygon at 512. The only large integer
comparison is a product of the first 513 numbers congruent to one mod eight.
-/

@[expose] public section
noncomputable section
open Real Real.BohrMollerup UnitDistance.Sqrt241.Numerics
namespace PositiveUnits

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private def prod8 : ℕ → ℕ
  | 0 => 1
  | n+1 => prod8 n * (1 + 8*n)

private theorem prod8_pos (n : ℕ) : 0 < prod8 n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [prod8]; positivity

private theorem prod8_eq (n : ℕ) :
    ∏ m ∈ Finset.range n, (1/8 + (m : ℝ)) = (prod8 n : ℝ) / 8^n := by
  induction n with
  | zero => simp [prod8]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, prod8, pow_succ]
    push_cast
    ring

private theorem ratio_integer :
    3453853 * prod8 513 ≤ 1000000 * (Nat.factorial 512 * 8^513) := by
  decide +kernel

private theorem ratio_lower (n : ℕ)
    (h : 3453853 * prod8 (n+1) ≤ 1000000 * (Nat.factorial n * 8^(n+1))) :
    (3453853:ℝ) / 1000000 ≤
      (Nat.factorial n : ℝ) / (∏ m ∈ Finset.range (n+1), (1/8 + (m:ℝ))) := by
  rw [prod8_eq, div_div_eq_mul_div, div_le_div_iff₀ (by norm_num)
    (Nat.cast_pos.mpr (prod8_pos _)), mul_comm _ (1000000:ℝ)]
  exact_mod_cast h

private theorem gamma_fe {y : ℝ} (hy : 0 < y) :
    (log ∘ Gamma) (y + 1) = (log ∘ Gamma) y + log y := by
  simp only [Function.comp_apply, Gamma_add_one hy.ne',
    log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm]

private theorem gamma_sequence {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) :
    x * log n + log ((Nat.factorial n : ℝ) /
      (∏ m ∈ Finset.range (n+1), (x + (m:ℝ)))) ≤ log (Gamma x) := by
  have h := ge_logGammaSeq convexOn_log_Gamma (fun {_} hy => gamma_fe hy) hx hn
  have hp : 0 < ∏ m ∈ Finset.range (n+1), (x + (m:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  rw [log_div (by positivity) hp.ne', log_prod (fun _ _ => by positivity), ← add_sub_assoc]
  simpa only [Function.comp_apply, Gamma_one, log_one, zero_add, logGammaSeq] using h

set_option exponentiation.threshold 600 in
theorem log_gamma_eighth : (201928:ℝ) / 100000 ≤ log (Gamma (1/8)) := by
  have h := gamma_sequence (by norm_num : (0:ℝ) < 1/8) 512 (by decide)
  have hl := log_ge_of_le_logLo (y := 3453853 / 1000000) (lo := 12394904 / 10000000)
    (by norm_num) (by decide +kernel)
  have hn := log_ge_of_le_logLo (y := 512) (lo := 62383246 / 10000000)
    (by norm_num) (by decide +kernel)
  push_cast at hl hn
  have hr := hl.trans (log_le_log (by norm_num) (ratio_lower 512 ratio_integer))
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem log_gamma_real :
    log (Gamma (1/2)) < log (Gamma (1/16)) := by
  have h := gamma_sequence (by norm_num : (0:ℝ) < 1/16) 1 (by decide)
  norm_num [Finset.prod_range_succ] at h
  have hl : log 4 ≤ log (Gamma (1/16)) :=
    (log_le_log (by norm_num) (by norm_num)).trans h
  rw [Gamma_one_half_eq]
  refine lt_of_lt_of_le (log_lt_log (by positivity) ?_) hl
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.pi_lt_four]

end PositiveUnits
