module

public import PositiveUnits.MixTransform
public import PositiveUnits.MomentGrid

/-!
# Logarithmic translation for independent local scales

An anisotropic Gaussian is a rescaling in the norm variable followed by
a fixed translation on the logarithmic hyperplane. Translating before
unfolding leaves the integral over the whole hyperplane unchanged.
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
variable {F : Type} [Field F] [NumberField F] {n : ℕ}


def rayScale (k : Pick F 15) : ℝ :=
  ∏ v, profile k v ^ mult v

theorem profile_pos (k : Pick F 15) (v : InfinitePlace F) : 0 < profile k v :=
  coeff_pos _ _

theorem rayScale_pos (k : Pick F 15) : 0 < rayScale k :=
  prod_pos fun v _ => pow_pos (profile_pos k v) _

theorem rayScale_log (k : Pick F 15) :
    log (rayScale k) = ∑ v, (mult v : ℝ) * log (profile k v) := by
  rw [rayScale,Real.log_prod (fun v _ => pow_ne_zero _ (profile_pos k v).ne')]
  simp only [log_pow]

theorem sum_degrees (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (mult v : ℝ) = (Module.finrank ℚ F : ℝ) := by
  exact_mod_cast (sum_mult_eq (K := F))

def translation (k : Pick F 15) : logSpace F := fun v =>
  (mult (v : InfinitePlace F) : ℝ) / 2 *
    (log (profile k v) - log (rayScale k) / Module.finrank ℚ F)

theorem full_translation (k : Pick F 15) (v : InfinitePlace F) :
    fullLog F (translation k) v = (mult v : ℝ)/2 *
      (log (profile k v) - log (rayScale k) / Module.finrank ℚ F) := by
  have h := fullLog_restrict F (fun w => (mult w : ℝ)/2 *
    (log (profile k w) - log (rayScale k) / Module.finrank ℚ F)) ?_
  · exact congrFun h v
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
    rw [← rayScale_log, ← Finset.sum_mul, sum_degrees]
    have hd := (finrank_pos_real F).ne'
    field_simp
    ring

theorem absorb (k : Pick F 15) {t : ℝ} (ht : 0 < t) (u : logSpace F)
    (v : InfinitePlace F) :
    heckeWeights F (rayScale k * t) (u + translation k) v =
      profile k v * heckeWeights F t u v := by
  rw [heckeWeights_add_right,full_translation,heckeWeights_mul_left F (rayScale_pos k).le ht.le,
    ← mul_assoc,Real.rpow_def_of_pos (rayScale_pos k),← exp_add]
  congr 1
  rw [show 2 * ((mult v:ℝ)/2 *
      (log (profile k v) - log (rayScale k) / Module.finrank ℚ F)) / mult v +
      log (rayScale k) * (1/(Module.finrank ℚ F:ℝ)) = log (profile k v) by
        have hm := mult_ne_zero_real F v
        have hd := (finrank_pos_real F).ne'
        field_simp
        ring, exp_log (profile_pos k v)]

theorem adjust_eq (k : Pick F 15) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (u : logSpace F) :
    adjusted (placeWeights F (heckeWeights F (b * (shrink F * t)) u)) k =
      placeWeights F (heckeWeights F (b * (rayScale k * t)) (u + translation k)) := by
  funext i
  rw [adjusted,weight_rescale F hb ht,at_place,at_place,at_place,
    mul_left_comm b (rayScale k),absorb k (mul_pos hb ht)]

variable {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

theorem unfold_translated (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (z : logSpace F) {t : ℝ} (ht : 0 < t) :
    packet P e t = ∫⁻ u in box F, ∑' p : I × Grid F, ENNReal.ofReal
      (gauss (placeWeights F (heckeWeights F (scale F C * t) (u + z))) (A.vec w p).val) := by
  rw [lintegral_tsum (fun p => ?_)]
  swap
  · simp only [gauss_eq]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_gaussTerm F (scale F C * t) (A.vec w p).val)).comp (continuous_id.add (continuous_const (y := z))) |>.aemeasurable
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := lintegral_gaussTerm_eq_norm_scaled F
    (RingOfIntegers.coe_injective.ne (A.nz i)) (mul_pos (scale_pos F C) ht).le
  rw [A.norm_x, scale_eq] at he
  have hn : (Ideal.absNorm (rep F C).val : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (rep F C))).ne'
  rw [show ((Ideal.absNorm (marked P (e i)).val : ℝ) * Ideal.absNorm (rep F C).val)^2 *
      ((Ideal.absNorm (rep F C).val : ℝ)⁻¹ ^ 2 * heckeBeta F * t) =
      heckeBeta F * (Ideal.absNorm (marked P (e i)).val : ℝ)^2 * t by field_simp] at he
  rw [← scale_eq] at he
  unfold ray
  let f := fun u => ENNReal.ofReal (gaussTerm F (scale F C * t) u (embeddingCoords F (A.x i : F)))
  rw [← he, ← lintegral_add_right_eq_self f z,
    lintegral_eq_tsum_box_shift F (fun u => f (u + z))]
  refine tsum_congr fun n => ?_
  simp only [Seeds.gauss_vec, unitProd, box, f, add_right_comm _ z]


def blended (P : S → Place F) (e : I → S → ℕ) (t : ℝ) :=
  ∑ k : Pick F 15, ENNReal.ofReal (law k) * packet P e (rayScale k * t)

theorem unfold_blended (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    blended P e t = ∫⁻ u in box F, ∑' p : I × Grid F, ENNReal.ofReal
      (cross (placeWeights F (heckeWeights F (scale F C * (shrink F * t)) u)) (A.vec w p).val) := by
  let U := fun (k : Pick F 15) (u : logSpace F) (p : I × Grid F) =>
    ENNReal.ofReal (gauss
      (placeWeights F (heckeWeights F (scale F C * (rayScale k * t)) (u + translation k)))
      (A.vec w p).val)
  have hm (k : Pick F 15) : Measurable (fun u => ENNReal.ofReal (law k) * ∑' p, U k u p) := by
    refine measurable_const.mul (Measurable.tsum ?_)
    intro p
    simp only [U, gauss_eq]
    exact ((ENNReal.continuous_ofReal.comp
      (continuous_gaussTerm F (scale F C * (rayScale k * t)) (A.vec w p).val)).comp
        (continuous_id.add (continuous_const (y := translation k)))).measurable
  calc
    _ = ∑ k : Pick F 15, ∫⁻ u in box F,
        ENNReal.ofReal (law k) * ∑' p, U k u p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        unfold_translated C A w (translation k) (mul_pos (rayScale_pos k) ht)]
    _ = _ := by
      rw [← lintegral_finsetSum' _ (fun k _ => (hm k).aemeasurable)]
      refine lintegral_congr fun u => ?_
      rw [← tsum_fintype (L := .unconditional _)]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun p => ?_
      rw [tsum_fintype, cross, ENNReal.ofReal_sum_of_nonneg
        (fun k _ => mul_nonneg (law_pos k).le (gauss_pos _ _).le)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_mul (law_pos k).le, adjust_eq k (scale_pos F C) ht]

end PositiveUnits.Mix
