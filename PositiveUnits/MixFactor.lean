module

public import PositiveUnits.MixScale
public import PositiveUnits.MixCoeff
public import PositiveUnits.MomentTail

/-!
# Contribution of the anisotropic scale to the Mellin transform

The product of independent local probabilities and the weighted product
defining the ray rescaling factor the Mellin correction into local ratios.
The shift gains enough to dominate the second ratio even after multiplying
over all places.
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

namespace PositiveUnits.Mix

open Moment

variable {F : Type} [Field F] [NumberField F]

def correction (F : Type) [Field F] [NumberField F] (σ : ℝ) :=
  ∏ v : InfinitePlace F, ratio (one v) σ

theorem correction_pos (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    0 < correction F σ :=
  prod_pos fun _ _ => ratio_pos _ _

theorem correction_log (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    log (correction F σ) = (nrComplexPlaces F:ℝ) * log (ratio false σ) := by
  rw [correction,log_prod (fun v _ => (ratio_pos _ _).ne'),
    sum_by_place F (fun b => log (ratio b σ)),ratio_real,log_one,mul_zero,zero_add]

theorem correction_lower (F : Type) [Field F] [NumberField F] {σ : ℝ}
    (h : 1 < ratio false σ) : 1 ≤ correction F σ := by
  apply (Real.log_le_log_iff one_pos (correction_pos F σ)).mp
  rw [log_one,correction_log]
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg h.le)

theorem correction_upper (F : Type) [Field F] [NumberField F] {σ : ℝ}
    (h : ratio false σ < 1.0003) : log (correction F σ) ≤ 0.0003 * deg F := by
  rw [correction_log,deg_eq]
  have hx : log (ratio false σ) ≤ 0.0003 := by
    linarith only [h,log_le_sub_one_of_pos (ratio_pos false σ)]
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F)),
    Nat.cast_nonneg (α := ℝ) (nrRealPlaces F),Nat.cast_nonneg (α := ℝ) (nrComplexPlaces F)]

theorem correction_shift (p : Profile F) {σ : ℝ} (hs : 1/16 < σ)
    (hσ : σ < 6251/100000) (hg : 201927/100000 < log (Gamma (2*σ)))
    (hd : 10000000 ≤ deg F) (h : ratio false (σ+1/256) < 1.0003) :
    16 * (correction F (σ+1/256) * scaled F (σ+1/256)) ≤ scaled F σ := by
  have hp := scaled_pos F (by linarith : 0 < σ+1/256)
  have hc := correction_pos F (σ+1/256)
  apply (Real.log_le_log_iff (by positivity) (scaled_pos F (by linarith : 0 < σ))).mp
  rw [log_mul (by norm_num) (mul_pos hc hp).ne', log_mul hc.ne' hp.ne']
  linarith only [log_shift_le p hs hσ hg, hd, correction_upper F h,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

def adjustRatio (b : Bool) (j : Digit 15) (σ : ℝ) :=
  base b j ^ ((if b then 1 else 2:ℝ)*σ)

theorem adjustRatio_pos (b : Bool) (j : Digit 15) (σ : ℝ) : 0 < adjustRatio b j σ :=
  Real.rpow_pos_of_pos (base_pos _ _) _

theorem log_adjustRatio (k : Pick F 15) (σ : ℝ) (v : InfinitePlace F) :
    log (adjustRatio (one v) (k v) σ) =
      (mult v:ℝ) * (-(log 128) * σ) + ((mult v:ℝ) * log (profile k v)) * (-σ) := by
  have hd : (if one v then 1 else 2:ℝ) = (mult v:ℝ) := by
    by_cases hr : IsReal v <;> simp [one,hr,mult]
  rw [adjustRatio,Real.log_rpow (base_pos _ _),hd,base,log_inv,
    log_mul (by norm_num) (coeff_pos _ _).ne']
  unfold profile
  ring

theorem scale_ratio (k : Pick F 15) (σ : ℝ) :
    rayScale k ^ (-σ) = shrink F ^ (-σ) * ∏ v, adjustRatio (one v) (k v) σ := by
  have hp := prod_pos (s := univ) (fun v _ => adjustRatio_pos (one v) (k v) σ)
  have h₀ := Real.rpow_pos_of_pos (shrink_pos F) (-σ)
  apply (Real.log_injOn_pos (Real.rpow_pos_of_pos (rayScale_pos k) (-σ)) (mul_pos h₀ hp))
  rw [log_mul h₀.ne' hp.ne',Real.log_rpow (shrink_pos F),Real.log_rpow (rayScale_pos k),
    shrink,log_inv, log_pow, rayScale_log,Real.log_prod (fun v _ => (adjustRatio_pos _ _ _).ne')]
  simp only [log_adjustRatio, Finset.sum_add_distrib,← Finset.sum_mul,sum_degrees]
  ring

theorem correction_eq (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    ∑ k : Pick F 15, law k * rayScale k ^ (-σ) = shrink F ^ (-σ) * correction F σ := by
  change _ = shrink F ^ (-σ) * ∏ v : InfinitePlace F,
    ∑ j : Digit 15, prob (one v) j * adjustRatio (one v) j σ
  rw [Fintype.prod_sum (κ := fun _ : InfinitePlace F => Digit 15)
    (fun v j => prob (one v) j * adjustRatio (one v) j σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scale_ratio,law,Finset.prod_mul_distrib,mul_left_comm]

variable {S I : Type} [Fintype S] [Fintype I]
variable (P : S → Place F) (e : I → S → ℕ)

theorem blended_meas : AEMeasurable (blended P e) (volume.restrict (Set.Ioi 0)) := by
  exact Finset.aemeasurable_fun_sum _
    (fun k _ => aemeasurable_const.mul (packet_meas P e (rayScale_pos k)))

theorem scale_integral (k : Pick F 15) {σ : ℝ} (hs : 0 < σ) :
    mellin σ (fun t => packet P e (rayScale k * t)) =
      ENNReal.ofReal (rayScale k ^ (-σ) * (factor F σ * orderSum P e σ)) := by
  have h : AEMeasurable (packet P e) (volume.restrict (Set.Ioi 0)) := by
    simpa only [one_mul] using packet_meas P e (by norm_num : (0:ℝ) < 1)
  rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (rayScale_pos k) _).le, ← packet_integral P e hs]
  exact lintegral_Ioi_mellin_scale (rayScale_pos k) σ _ h

theorem blended_integral {σ : ℝ} (hs : 0 < σ) :
    mellin σ (blended P e) =
      ENNReal.ofReal ((correction F σ * scaled F σ) * orderSum P e σ) := by
  have h (k : Pick F 15) : 0 ≤ law k * rayScale k ^ (-σ) :=
    mul_nonneg (law_pos _).le (Real.rpow_pos_of_pos (rayScale_pos k) _).le
  rw [scaled,mul_left_comm (correction F σ),← mul_assoc,← correction_eq,mul_assoc,
    ENNReal.ofReal_mul (sum_nonneg fun k _ => h k),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => h k), Finset.sum_mul]
  unfold mellin blended
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum' (f := fun (k : Pick F 15) (t : ℝ) =>
    ENNReal.ofReal (t ^ (σ-1)) * (ENNReal.ofReal (law k) * packet P e (rayScale k*t)))
    _ (fun k _ => (mellin_meas σ).mul (aemeasurable_const.mul
      (packet_meas P e (rayScale_pos k))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_left_comm (ENNReal.ofReal (_ ^ (σ-1))) (ENNReal.ofReal (law k))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (law_pos k).le,
    mul_assoc,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (rayScale_pos k) _).le]
  exact congrArg (fun x => ENNReal.ofReal (law k) * x) (scale_integral P e k hs)

end PositiveUnits.Mix
