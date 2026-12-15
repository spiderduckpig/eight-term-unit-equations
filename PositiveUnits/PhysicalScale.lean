module

public import PositiveUnits.PhysicalBlend

/-!
# Unfolding an arbitrary finite mixture at every infinite place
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

def rayScale (k : InfinitePlace F → ι) : ℝ :=
  ∏ v, A.profile k v ^ mult v

theorem rayScale_pos (k : InfinitePlace F → ι) : 0 < A.rayScale k :=
  prod_pos fun v _ => pow_pos (A.profile_pos k v) _

theorem rayScale_log (k : InfinitePlace F → ι) :
    log (A.rayScale k) = ∑ v, (mult v : ℝ) * log (A.profile k v) := by
  rw [rayScale,Real.log_prod (fun v _ => pow_ne_zero _ (A.profile_pos k v).ne')]
  simp only [log_pow]

def translation (k : InfinitePlace F → ι) : logSpace F := fun v =>
  (mult (v : InfinitePlace F) : ℝ) / 2 *
    (log (A.profile k v) - log (A.rayScale k) / Module.finrank ℚ F)

theorem full_translation (k : InfinitePlace F → ι) (v : InfinitePlace F) :
    fullLog F (A.translation k) v = (mult v : ℝ)/2 *
      (log (A.profile k v) - log (A.rayScale k) / Module.finrank ℚ F) := by
  have h := fullLog_restrict F (fun w => (mult w : ℝ)/2 *
    (log (A.profile k w) - log (A.rayScale k) / Module.finrank ℚ F)) ?_
  · exact congrFun h v
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
    rw [← A.rayScale_log, ← Finset.sum_mul, Mix.sum_degrees]
    have hd := (finrank_pos_real F).ne'
    field_simp
    ring

theorem absorb (k : InfinitePlace F → ι) {t : ℝ} (ht : 0 < t) (u : logSpace F)
    (v : InfinitePlace F) :
    heckeWeights F (A.rayScale k * t) (u + A.translation k) v =
      A.profile k v * heckeWeights F t u v := by
  rw [heckeWeights_add_right,A.full_translation,heckeWeights_mul_left F (A.rayScale_pos k).le ht.le,
    ← mul_assoc,Real.rpow_def_of_pos (A.rayScale_pos k),← exp_add]
  congr 1
  rw [show 2 * ((mult v:ℝ)/2 *
      (log (A.profile k v) - log (A.rayScale k) / Module.finrank ℚ F)) / mult v +
      log (A.rayScale k) * (1/(Module.finrank ℚ F:ℝ)) = log (A.profile k v) by
        have hm := mult_ne_zero_real F v
        have hd := (finrank_pos_real F).ne'
        field_simp
        ring, exp_log (A.profile_pos k v)]

theorem adjust_eq (k : InfinitePlace F → ι) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (u : logSpace F) :
    A.adjusted (placeWeights F (heckeWeights F (b * (shrink F * t)) u)) k =
      placeWeights F (heckeWeights F (b * (A.rayScale k * t)) (u + A.translation k)) := by
  funext i
  rw [adjusted,weight_rescale F hb ht,at_place,at_place,at_place,
    mul_left_comm b (A.rayScale k),A.absorb k (mul_pos hb ht)]

variable {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

variable [Fintype ι]

def blended (P : S → Place F) (e : I → S → ℕ) (t : ℝ) :=
  ∑ k : InfinitePlace F → ι, ENNReal.ofReal (A.law k) * packet P e (A.rayScale k * t)

theorem unfold_blended (C : ClassGroup (𝓞 F)) (D : Seeds P (rep F C) e)
    (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    A.blended P e t = ∫⁻ u in box F, ∑' p : I × Grid F, ENNReal.ofReal
      (A.value (placeWeights F (heckeWeights F (scale F C * (shrink F * t)) u)) (D.vec w p).val) := by
  let U := fun (k : InfinitePlace F → ι) (u : logSpace F) (p : I × Grid F) =>
    ENNReal.ofReal (gauss
      (placeWeights F (heckeWeights F (scale F C * (A.rayScale k * t)) (u + A.translation k)))
      (D.vec w p).val)
  have hm (k : InfinitePlace F → ι) : Measurable (fun u => ENNReal.ofReal (A.law k) * ∑' p, U k u p) := by
    refine measurable_const.mul (Measurable.tsum ?_)
    intro p
    simp only [U, gauss_eq]
    exact ((ENNReal.continuous_ofReal.comp
      (continuous_gaussTerm F (scale F C * (A.rayScale k * t)) (D.vec w p).val)).comp
        (continuous_id.add (continuous_const (y := A.translation k)))).measurable
  calc
    _ = ∑ k : InfinitePlace F → ι, ∫⁻ u in box F,
        ENNReal.ofReal (A.law k) * ∑' p, U k u p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Mix.unfold_translated C D w (A.translation k) (mul_pos (A.rayScale_pos k) ht)]
    _ = _ := by
      rw [← lintegral_finsetSum' _ (fun k _ => (hm k).aemeasurable)]
      refine lintegral_congr fun u => ?_
      rw [← tsum_fintype (L := .unconditional _)]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun p => ?_
      rw [tsum_fintype,A.expand, ENNReal.ofReal_sum_of_nonneg
        (fun k _ => mul_nonneg (A.law_pos k).le (gauss_pos _ _).le)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_mul (A.law_pos k).le, A.adjust_eq k (scale_pos F C) ht]

end Blend

end PositiveUnits.Physical
