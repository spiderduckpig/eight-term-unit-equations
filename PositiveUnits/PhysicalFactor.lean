module

public import PositiveUnits.PhysicalScale
public import PositiveUnits.MixFactor

/-!
# Factoring the Mellin integral of a finite mixture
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

namespace Blend
variable {F : Type} [Field F] [NumberField F] {ι : Type} (A : Blend ι)

def base (b : Bool) (j : ι) := (128 * A.z b j)⁻¹

theorem base_pos (b : Bool) (j : ι) : 0 < A.base b j :=
  inv_pos.mpr (mul_pos (by norm_num) (A.hz _ _))

variable [Fintype ι]

def ratio (b : Bool) (σ : ℝ) := ∑ j : ι, A.p b j *
  A.base b j ^ ((if b then 1 else 2:ℝ)*σ)

theorem ratio_pos [Nonempty ι] (b : Bool) (σ : ℝ) : 0 < A.ratio b σ :=
  sum_pos (fun j _ => mul_pos (A.hp b j) (Real.rpow_pos_of_pos (A.base_pos _ _) _)) univ_nonempty

theorem continuous_ratio (b : Bool) : Continuous (A.ratio b) := by
  unfold ratio
  fun_prop (disch := first | exact (A.base_pos _ _).ne' | exact (A.base_pos _ _).le)

def correction (F : Type) [Field F] [NumberField F] (σ : ℝ) :=
  ∏ v : InfinitePlace F, A.ratio (one v) σ

theorem correction_pos [Nonempty ι] (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    0 < A.correction F σ :=
  prod_pos fun _ _ => A.ratio_pos _ _

theorem correction_log [Nonempty ι] (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    log (A.correction F σ) = (nrRealPlaces F:ℝ) * log (A.ratio true σ) +
      (nrComplexPlaces F:ℝ) * log (A.ratio false σ) := by
  rw [correction,log_prod (fun v _ => (A.ratio_pos _ _).ne'),
    sum_by_place F (fun b => log (A.ratio b σ))]

def adjustRatio (b : Bool) (j : ι) (σ : ℝ) :=
  A.base b j ^ ((if b then 1 else 2:ℝ)*σ)

omit [Fintype ι] in
theorem adjustRatio_pos (b : Bool) (j : ι) (σ : ℝ) : 0 < A.adjustRatio b j σ :=
  Real.rpow_pos_of_pos (A.base_pos _ _) _

omit [NumberField F] [Fintype ι] in
theorem log_adjustRatio (k : InfinitePlace F → ι) (σ : ℝ) (v : InfinitePlace F) :
    log (A.adjustRatio (one v) (k v) σ) =
      (mult v:ℝ) * (-(log 128) * σ) + ((mult v:ℝ) * log (A.profile k v)) * (-σ) := by
  have hd : (if one v then 1 else 2:ℝ) = (mult v:ℝ) := by
    by_cases hr : IsReal v <;> simp [one,hr,mult]
  rw [adjustRatio,Real.log_rpow (A.base_pos _ _),hd,base,log_inv,
    log_mul (by norm_num) (A.hz _ _).ne']
  unfold profile
  ring

omit [Fintype ι] in
theorem scale_ratio (k : InfinitePlace F → ι) (σ : ℝ) :
    A.rayScale k ^ (-σ) = shrink F ^ (-σ) * ∏ v, A.adjustRatio (one v) (k v) σ := by
  have hp := prod_pos (s := univ) (fun v _ => A.adjustRatio_pos (one v) (k v) σ)
  have h₀ := Real.rpow_pos_of_pos (shrink_pos F) (-σ)
  apply (Real.log_injOn_pos (Real.rpow_pos_of_pos (A.rayScale_pos k) (-σ)) (mul_pos h₀ hp))
  rw [log_mul h₀.ne' hp.ne',Real.log_rpow (shrink_pos F),Real.log_rpow (A.rayScale_pos k),
    shrink,log_inv, log_pow, A.rayScale_log,Real.log_prod (fun v _ => (A.adjustRatio_pos _ _ _).ne')]
  simp only [A.log_adjustRatio, Finset.sum_add_distrib,← Finset.sum_mul,Mix.sum_degrees]
  ring

theorem correction_eq (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    ∑ k : InfinitePlace F → ι, A.law k * A.rayScale k ^ (-σ) = shrink F ^ (-σ) * A.correction F σ := by
  change _ = shrink F ^ (-σ) * ∏ v : InfinitePlace F,
    ∑ j : ι, A.p (one v) j * A.adjustRatio (one v) j σ
  rw [Fintype.prod_sum (κ := fun _ : InfinitePlace F => ι)
    (fun v j => A.p (one v) j * A.adjustRatio (one v) j σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [A.scale_ratio,law,Finset.prod_mul_distrib,mul_left_comm]

variable {S I : Type} [Fintype S] [Fintype I]
variable (P : S → Place F) (e : I → S → ℕ)

theorem blended_meas : AEMeasurable (A.blended P e) (volume.restrict (Set.Ioi 0)) := by
  exact Finset.aemeasurable_fun_sum _
    (fun k _ => aemeasurable_const.mul (packet_meas P e (A.rayScale_pos k)))

omit [Fintype ι] in
theorem scale_integral (k : InfinitePlace F → ι) {σ : ℝ} (hs : 0 < σ) :
    mellin σ (fun t => packet P e (A.rayScale k * t)) =
      ENNReal.ofReal (A.rayScale k ^ (-σ) * (factor F σ * orderSum P e σ)) := by
  have h : AEMeasurable (packet P e) (volume.restrict (Set.Ioi 0)) := by
    simpa only [one_mul] using packet_meas P e (by norm_num : (0:ℝ) < 1)
  rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (A.rayScale_pos k) _).le, ← packet_integral P e hs]
  exact lintegral_Ioi_mellin_scale (A.rayScale_pos k) σ _ h

theorem blended_integral {σ : ℝ} (hs : 0 < σ) :
    mellin σ (A.blended P e) =
      ENNReal.ofReal ((A.correction F σ * scaled F σ) * orderSum P e σ) := by
  have h (k : InfinitePlace F → ι) : 0 ≤ A.law k * A.rayScale k ^ (-σ) :=
    mul_nonneg (A.law_pos _).le (Real.rpow_pos_of_pos (A.rayScale_pos k) _).le
  rw [scaled,mul_left_comm (A.correction F σ),← mul_assoc,← A.correction_eq,mul_assoc,
    ENNReal.ofReal_mul (sum_nonneg fun k _ => h k),
    ENNReal.ofReal_sum_of_nonneg (fun k _ => h k), Finset.sum_mul]
  unfold mellin blended
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum' (f := fun (k : InfinitePlace F → ι) (t : ℝ) =>
    ENNReal.ofReal (t ^ (σ-1)) * (ENNReal.ofReal (A.law k) * packet P e (A.rayScale k*t)))
    _ (fun k _ => (mellin_meas σ).mul (aemeasurable_const.mul
      (packet_meas P e (A.rayScale_pos k))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_left_comm (ENNReal.ofReal (_ ^ (σ-1))) (ENNReal.ofReal (A.law k))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (A.law_pos k).le,
    mul_assoc,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (A.rayScale_pos k) _).le]
  exact congrArg (fun x => ENNReal.ofReal (A.law k) * x) (A.scale_integral P e k hs)

end Blend

end PositiveUnits.Physical
