module

public import PositiveUnits.UniformGrid
public import PositiveUnits.PhysicalPackets
public import PositiveUnits.UniformBox
public import PositiveUnits.MixPackets

/-!
# Averaging the four weighted sums on each ideal class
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

namespace PositiveUnits.Uniform

open Moment
open Mix (one whereAt at_place sum_by_place)
open Physical (Blend blendSum blendSum_meas blend_paid blended_fibers)

open Independent hiding discount discount_pos retained

def budget (F : Type) [Field F] [NumberField F] (R : ℝ) := R * boost (Module.finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

theorem small_class (p : Profile F) (hLayer : Bounds F) (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {t R : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (hR : Real.exp (464/1000 * Module.finrank ℚ F) ≤ budget F R)
    (h : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8)) :
    HK.blended P e t ≤ ENNReal.ofReal (16 * (2 * budget F R) * t ^ (7/16 : ℝ) * dev F C t) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * K.blended P e t +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * H.blended P e t +
      ENNReal.ofReal (1/4) * HH.blended P e t := by
  let B := 2 * budget F R
  have hB : 1 ≤ B := by
    have h₀ : 1 ≤ budget F R := (Real.one_le_exp_iff.mpr (by positivity)).trans hR
    unfold B
    linarith
  have hr : 0 < B := zero_lt_one.trans_le hB
  have hd : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
  have ha (u : logSpace F) (i : index F) :
      0 < placeWeights F (heckeWeights F (scale F C * (shrink F*t)) u) i := by
    rcases i with v | ⟨v,j⟩ <;> exact heckeWeights_pos F
      (mul_pos (scale_pos F C) (mul_pos (shrink_pos F) ht)) _ _
  have hθ (u : logSpace F) :
      theta (idealZLattice F (FractionalIdeal.mk0 F (rep F C)))
        (placeWeights F (heckeWeights F (scale F C * t) u)) =
      heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) := by
    unfold theta heckeTheta
    exact tsum_congr fun v => gauss_eq _ _ _
  rw [HK.unfold_blended C A w ht]
  refine le_trans (lintegral_mono (g := fun u =>
    ENNReal.ofReal (PositiveUnits.low t B) + ENNReal.ofReal (4 * B * t ^ (7/16 : ℝ)) *
      ENNReal.ofReal (heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) - 1) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * blendSum K C A w t u +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * blendSum H C A w t u +
      ENNReal.ofReal (1/4) * blendSum HH C A w t u) fun u => ?_) ?_
  · have hb := small_grid (x := A.vec w) p (ha u)
      (weight_rescale F (scale_pos F C) ht u)
      (A.eligible w hp he) hLayer.degree ht hlt (Uniform.retained hLayer C A w ht hlt u) hR h rfl
    rw [hθ] at hb
    exact hb
  · rw [blend_paid HH C A w ht,blend_paid H C A w ht,blend_paid K C A w ht]
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (dev_payment F C w hB ht))
    change _ ≤ ENNReal.ofReal (PositiveUnits.low t B * unitBoxVol F +
      4 * B * t ^ (7/16 : ℝ) * (2 * dev F C t))
    rw [lintegral_add_left measurable_const, setLIntegral_const, box_volume,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_tail F C w ht,
      ENNReal.ofReal_add (mul_nonneg (low_nonneg ht hr.le) (unitBoxVol_pos F).le)
        (by positivity), ENNReal.ofReal_mul (low_nonneg ht hr.le),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B * t ^ (7/16 : ℝ))]

variable (P : S → Place F) (e : I → S → ℕ)

theorem small_packets (p : Profile F) (hLayer : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (464/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) :
    HK.blended P e t ≤ ENNReal.ofReal (16 * (2 * budget F R) * t ^ (7/16 : ℝ) *
      (heckeF F t - heckeFConst F)) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * K.blended P e t +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * H.blended P e t +
      ENNReal.ofReal (1/4) * HH.blended P e t := by
  let g : I → ClassGroup (𝓞 F) := fun i => (ClassGroup.mk0 (marked P (e i)))⁻¹
  have hdev : heckeF F t - heckeFConst F = ∑ C, dev F C t := by
    rw [heckeF, heckeFConst]
    simp only [dev, zeroTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  rw [blended_fibers P e HK g,blended_fibers P e K g,
    blended_fibers P e H g,blended_fibers P e HH g,
    hdev, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
    intro C _
    have : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
    have : 0 < budget F R := (Real.exp_pos _).trans_le hR
    positivity),Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C _ => ?_
  let f : {i // g i = C} → S → ℕ := fun i => e i.val
  have hc (i : {i // g i = C}) :
      ClassGroup.mk0 (marked P (f i)) = (ClassGroup.mk0 (rep F C))⁻¹ := by
    rw [rep_class, ← i.property]
    simp [g, f]
  obtain ⟨A⟩ := seeds_of_class hc
  exact Uniform.small_class p hLayer C A w hp (he.comp Subtype.val_injective) ht hlt hR hn

end PositiveUnits.Uniform
