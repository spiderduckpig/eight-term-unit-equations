module

public import PositiveUnits.PhysicalPrices

/-!
# Bounding the four error terms after integration
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace DedekindResidue
open NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory Real Filter Topology Finset
open scoped Classical nonZeroDivisors ENNReal Real

namespace PositiveUnits.Physical

open Moment
open Mix (Digit Pick one whereAt at_place sum_by_place)

variable {σ : ℝ} (F : Type) [Field F] [NumberField F]

theorem main_correction (q : Prices σ) :
    1 ≤ (HK 2).correction F σ := by
  apply (Real.log_le_log_iff one_pos ((HK 2).correction_pos F σ)).mp
  rw [log_one, Blend.correction_log,ratio_real_two,log_one,mul_zero,zero_add]
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg q.main.le)

theorem fourth_correction (q : Prices σ) :
    (H 4).correction F σ ≤ 1 := by
  apply (Real.log_le_log_iff ((H 4).correction_pos F σ) one_pos).mp
  rw [log_one, Blend.correction_log,ratio_real_four,log_one,mul_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (log_nonpos ((H 4).ratio_pos _ _).le q.square.le)

theorem shifted_correction (q : Prices σ) :
    log ((HK 2).correction F (σ+1/256)) ≤ 0.0004 * deg F := by
  rw [Blend.correction_log,ratio_real_two,log_one,mul_zero,zero_add,deg_eq]
  have hx : log ((HK 2).ratio false (σ+1/256)) ≤ 0.0004 := by
    linarith only [q.shifted,log_le_sub_one_of_pos ((HK 2).ratio_pos false (σ+1/256))]
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F)),
    Nat.cast_nonneg (α := ℝ) (nrRealPlaces F), Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F)]

private theorem real_cost (hs : 0 < σ) (hσ : σ < 6251/100000) :
    log (((4:ℝ)/3)^σ) ≤ 0.02 := by
  have he : log ((4:ℝ)/3) ≤ 0.3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.log_rpow (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he hs.le,hσ]

private theorem error_cost {ι : Type} [Fintype ι] [Nonempty ι] (A : Blend ι)
    (hd : 10000000 ≤ deg F) {r : ℝ} (hr : 0.021 ≤ r)
    (hu : log (A.ratio true σ) ≤ 0.02)
    (hv : log (A.ratio false σ) ≤ 2*r-0.00005) :
    exp (-r*deg F) * A.correction F σ ≤ 1/8 := by
  apply (Real.log_le_log_iff (mul_pos (exp_pos _) (A.correction_pos F σ)) (by norm_num)).mp
  rw [log_mul (exp_pos _).ne' (A.correction_pos F σ).ne',log_exp,Blend.correction_log,
    log_div one_ne_zero (by norm_num),log_one]
  have h₁ : log (A.ratio true σ) ≤ r-0.000025 := by linarith
  have he := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (nrRealPlaces F))
  have hf := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F))
  rw [deg_eq] at hd ⊢
  linarith only [he,hf,hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem below_cost (q : Prices σ) (hd : 10000000 ≤ deg F)
    (hs : 0 < σ) (hσ : σ < 6251/100000) :
    gate (Module.finrank ℚ F) * (HK 1).correction F σ ≤ 1/8 := by
  refine error_cost F (HK 1) hd (r := 227/10000) (by norm_num) ?_ ?_
  · rw [ratio_HK_real,show (4:ℝ)/(((1:ℕ):ℝ)+2) = 4/3 by norm_num]
    exact real_cost hs hσ
  · rw [log_le_iff_le_exp ((HK 1).ratio_pos _ _)]
    refine q.below.le.trans (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5))
    norm_num [Finset.sum_range_succ,Nat.factorial]

theorem above_cost (q : Prices σ) (hd : 10000000 ≤ deg F)
    (hs : 0 < σ) (hσ : σ < 6251/100000) :
    delta (Module.finrank ℚ F) * (H 3).correction F σ ≤ 1/8 := by
  refine error_cost F (H 3) hd (r := 2198/100000) (by norm_num) ?_ ?_
  · rw [ratio_real,show (4:ℝ)/((3:ℕ):ℝ) = 4/3 by norm_num]
    exact real_cost hs hσ
  · rw [log_le_iff_le_exp ((H 3).ratio_pos _ _)]
    refine q.above.le.trans (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5))
    norm_num [Finset.sum_range_succ,Nat.factorial]

variable {F}

theorem correction_shift (p : Profile F) {σ : ℝ} (hs : 1/16 < σ)
    (hσ : σ < 6251/100000) (hg : 201927/100000 < log (Gamma (2*σ)))
    (hd : 10000000 ≤ deg F) (q : Prices σ) :
    16 * ((HK 2).correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ := by
  have hp := scaled_pos F (by linarith : 0 < σ+1/256)
  have hc := (HK 2).correction_pos F (σ+1/256)
  apply (Real.log_le_log_iff (by positivity) (scaled_pos F (by linarith : 0 < σ))).mp
  rw [log_mul (by norm_num) (mul_pos hc hp).ne', log_mul hc.ne' hp.ne']
  linarith only [log_shift_le p hs hσ hg, hd, shifted_correction F q,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

end PositiveUnits.Physical
