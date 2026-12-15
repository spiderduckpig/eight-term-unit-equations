module

public import PositiveUnits.Discard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Cost of excluding dependent tuples

The number of short relations grows at most polynomially in d and
as t^(-56/d) in the small-scale parameter. The Fourier comparison
can pay this cost out of the factor already present in its bound.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real
namespace PositiveUnits.Independent

def width (d : ℕ) (t : ℝ) := (d:ℝ) / t ^ (1/(d:ℝ))
def cutoff (d : ℕ) (t : ℝ) := ⌈(2:ℝ)^32 * width d t⌉₊
def discount (d : ℕ) := exp (-(434/10000) * d)
def half (d : ℕ) := ((2:ℝ) ^ d)⁻¹

variable {d : ℕ} {t : ℝ}

theorem discount_pos (d : ℕ) : 0 < discount d := exp_pos _
theorem half_pos (d : ℕ) : 0 < half d := by unfold half; positivity

theorem width_ge (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (ht' : t ≤ 1/4) :
    1 ≤ width d t := by
  have hp : 0 < (d:ℝ) := by linarith
  rw [width, le_div_iff₀ (by positivity), one_mul]
  exact (Real.rpow_le_one ht.le (by linarith) (by positivity)).trans (by linarith)

theorem cutoff_ge (d : ℕ) {t : ℝ} (ht : 0 < t) :
    40000 * (65536 * width d t) ≤ cutoff d t := by
  refine le_trans ?_ (Nat.le_ceil ((2:ℝ)^32 * width d t))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by
    unfold width
    positivity)

theorem cutoff_pos (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (ht' : t ≤ 1/4) :
    0 < cutoff d t := by
  apply Nat.cast_pos (α := ℝ) |>.mp
  exact lt_of_lt_of_le (by linarith [width_ge hd ht ht']) (cutoff_ge d ht)

private theorem log_degree (hd : 10000000 ≤ (d:ℝ)) :
    log (d:ℝ) ≤ 63 + d/10000000 := by
  have hp : 0 < (d:ℝ) := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (d:ℝ)/10^7 by positivity)
  rw [log_div hp.ne' (by norm_num),log_pow] at h
  push_cast at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

private theorem log_cutoff (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (ht' : t ≤ 1/4) :
    log (cutoff d t) ≤ 96 + d/10000000 - (1/(d:ℝ)) * log t := by
  have hp : 0 < (d:ℝ) := by linarith
  have hu : (cutoff d t:ℝ) ≤ 2^33 * width d t := by
    refine (Nat.ceil_lt_add_one (by unfold width; positivity :
      (0:ℝ) ≤ 2^32 * width d t)).le.trans ?_
    linarith only [width_ge hd ht ht']
  have hw : 0 < width d t := by unfold width; positivity
  have h := log_le_log (Nat.cast_pos.mpr (cutoff_pos hd ht ht')) hu
  rw [log_mul (by positivity) hw.ne', log_pow, width, log_div hp.ne' (by positivity),
    log_rpow ht] at h
  push_cast at h
  linarith [log_degree hd, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem log_loss {D : ℕ} (hD : 0 < D) : log (loss D) ≤ 900 + 56*log D := by
  have hp : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hs : (1:ℝ) ≤ size D := by
    unfold size
    push_cast
    exact one_le_pow₀ (by linarith)
  have hs' : (0:ℝ) < size D := by linarith
  have hu := Real.log_le_log (by positivity)
    (show (2:ℝ)*size D + 1 ≤ 3 * (size D:ℝ) by linarith)
  rw [log_mul (by norm_num) hs'.ne',size] at hu
  push_cast at hu
  rw [log_pow, log_mul (by norm_num) (by positivity)] at hu
  push_cast at hu
  rw [loss,log_mul (by norm_num) (by positivity),log_pow, size]
  push_cast
  linarith only [hu, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem loss_cost {B : ℝ} (hd : 10000000 ≤ (d:ℝ)) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hB : exp (305/1000 * d) ≤ B) :
    2 * (loss (cutoff d t) / discount d ^ 7) ≤ B / t ^ (1/16 : ℝ) := by
  have hp : 0 < (d:ℝ) := by linarith
  have hc := cutoff_pos hd ht ht'
  have hδ := discount_pos d
  have hl : 0 < loss (cutoff d t) := by unfold loss; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right hB (by positivity))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_div hl.ne' (by positivity),
    log_pow, discount, log_exp,log_div (by positivity) (by positivity), log_exp, log_rpow ht]
  push_cast
  have hr : 56 * (1/(d:ℝ)) ≤ 1/16 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  linarith only [hd,log_loss hc,log_cutoff hd ht ht',
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonpos_right hr (Real.log_nonpos ht.le (by linarith))]

theorem small_cost {σ : ℝ} (hd : 10000000 ≤ (d:ℝ))
    (hσ : σ < 6251/100000) (h2 : log 2 ≤ 6932/10000) :
    3 * discount d * (half d) ^ (-σ) ≤ 1/4 := by
  have hδ := discount_pos d
  have hh := half_pos d
  rw [le_div_iff₀ (by norm_num)]
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [log_mul (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hδ.ne',discount,log_exp,log_rpow hh, half,log_inv,log_pow,log_one]
  have h : σ*log 2 ≤ (6251/100000)*(6932/10000) := by
    refine mul_le_mul hσ.le h2 (log_nonneg (by norm_num)) (by norm_num)
  linarith only [hd,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end PositiveUnits.Independent
