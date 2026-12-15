module

public import PositiveUnits.PhysicalGrid
public import PositiveUnits.PhysicalFactor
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

namespace PositiveUnits.Physical

open Moment
open Mix (Digit Pick one whereAt at_place sum_by_place)

open Independent hiding discount discount_pos retained

def budget (F : Type) [Field F] [NumberField F] (R : ℝ) := R * boost (Module.finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

def blendSum {ι : Type} [Fintype ι] (D : Blend ι) (C : ClassGroup (𝓞 F))
    (A : Seeds P (rep F C) e) (w : RealPlace F) (t : ℝ) (u : logSpace F) :=
  ∑' i : I × Grid F, ENNReal.ofReal
      (D.value (placeWeights F (heckeWeights F (scale F C * (shrink F*t)) u)) (A.vec w i).val)

theorem blendSum_meas {ι : Type} [Fintype ι] (D : Blend ι) (C : ClassGroup (𝓞 F))
    (A : Seeds P (rep F C) e) (w : RealPlace F) {t : ℝ} (ht : 0 < t) :
    Measurable (blendSum D C A w t) := by
  refine Measurable.tsum fun i => ?_
  apply Measurable.ennreal_ofReal
  simp only [D.expand]
  refine Finset.measurable_fun_sum _ fun k _ => measurable_const.mul ?_
  simp only [D.adjust_eq k (scale_pos F C) ht, gauss_eq]
  exact ((continuous_gaussTerm F (scale F C * (D.rayScale k * t)) (A.vec w i).val).comp
    (continuous_id.add (continuous_const (y := D.translation k)))).measurable

theorem blend_paid {ι : Type} [Fintype ι] (D : Blend ι) (C : ClassGroup (𝓞 F))
    (A : Seeds P (rep F C) e) (w : RealPlace F) {t : ℝ} (ht : 0 < t)
    (f : logSpace F → ℝ≥0∞) (q : ℝ) :
    (∫⁻ u in box F, f u + ENNReal.ofReal q * blendSum D C A w t u) =
      (∫⁻ u in box F, f u) + ENNReal.ofReal q * D.blended P e t := by
  have hm : Measurable (fun u => ENNReal.ofReal q * blendSum D C A w t u) :=
    measurable_const.mul (blendSum_meas D C A w ht)
  rw [lintegral_add_right _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,D.unfold_blended C A w ht]
  rfl

theorem small_class (p : Profile F) (hLayer : Bounds F) (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {t R : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (hR : Real.exp (314/1000 * Module.finrank ℚ F) ≤ budget F R)
    (h : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8)) :
    (HK 2).blended P e t ≤ ENNReal.ofReal (16 * (2 * budget F R) * t ^ (7/16 : ℝ) * dev F C t) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * (HK 1).blended P e t +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * (H 3).blended P e t +
      ENNReal.ofReal (1/4) * (H 4).blended P e t := by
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
  rw [(HK 2).unfold_blended C A w ht]
  refine le_trans (lintegral_mono (g := fun u =>
    ENNReal.ofReal (PositiveUnits.low t B) + ENNReal.ofReal (4 * B * t ^ (7/16 : ℝ)) *
      ENNReal.ofReal (heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) - 1) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * blendSum (HK 1) C A w t u +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * blendSum (H 3) C A w t u +
      ENNReal.ofReal (1/4) * blendSum (H 4) C A w t u) fun u => ?_) ?_
  · have hb := small_grid (x := A.vec w) p (ha u)
      (weight_rescale F (scale_pos F C) ht u)
      (A.eligible w hp he) hLayer.degree ht hlt (Independent.retained hLayer C A w ht hlt u) hR h rfl
    rw [hθ] at hb
    exact hb
  · rw [blend_paid (H 4) C A w ht,blend_paid (H 3) C A w ht,blend_paid (HK 1) C A w ht]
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

theorem blended_fibers {ι : Type} [Fintype ι] (D : Blend ι)
    (g : I → ClassGroup (𝓞 F)) (t : ℝ) :
    D.blended P e t = ∑ C, D.blended P (fun i : {i // g i = C} => e i.val) t := by
  unfold Blend.blended
  simp only [Mix.packet_fibers P e g,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem small_packets (p : Profile F) (hLayer : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (314/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) :
    (HK 2).blended P e t ≤ ENNReal.ofReal (16 * (2 * budget F R) * t ^ (7/16 : ℝ) *
      (heckeF F t - heckeFConst F)) +
      ENNReal.ofReal (gate (Module.finrank ℚ F)) * (HK 1).blended P e t +
      ENNReal.ofReal (delta (Module.finrank ℚ F)) * (H 3).blended P e t +
      ENNReal.ofReal (1/4) * (H 4).blended P e t := by
  let g : I → ClassGroup (𝓞 F) := fun i => (ClassGroup.mk0 (marked P (e i)))⁻¹
  have hdev : heckeF F t - heckeFConst F = ∑ C, dev F C t := by
    rw [heckeF, heckeFConst]
    simp only [dev, zeroTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  rw [blended_fibers P e (HK 2) g,blended_fibers P e (HK 1) g,
    blended_fibers P e (H 3) g,blended_fibers P e (H 4) g,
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
  exact Physical.small_class p hLayer C A w hp (he.comp Subtype.val_injective) ht hlt hR hn

end PositiveUnits.Physical
