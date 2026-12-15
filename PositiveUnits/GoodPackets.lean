module

public import PositiveUnits.GaussianBox

/-!
# Averaging the residual first moment

The discarded mass is bounded by a second copy of the packet at
a smaller argument. Unfolding is exact on the logarithmic box.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.InfinitePlace NumberField.mixedEmbedding
open DedekindResidue MeasureTheory
open scoped Classical nonZeroDivisors Real ENNReal

namespace PositiveUnits.Independent
open Moment

variable (F : Type) [Field F] [NumberField F]

def penalty := 3 * discount (Module.finrank ℚ F)
def cost (R : ℝ) := 4 * amplify F R

theorem penalty_pos : 0 < penalty F := mul_pos (by norm_num) (discount_pos _)

theorem half_rescale {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (u : logSpace F)
    (i : index F) :
    placeWeights F (heckeWeights F (b*t) u) i / 2 =
      placeWeights F (heckeWeights F (b*(half (Module.finrank ℚ F)*t)) u) i := by
  let d := Module.finrank ℚ F
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have he : (half d) ^ (1/(d:ℝ)) = (2:ℝ)⁻¹ := by
    rw [half, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_one_div, div_self hp.ne', Real.rpow_one]
  have hw (v : InfinitePlace F) : heckeWeights F (b*t) u v /2 =
      heckeWeights F (b*(half d*t)) u v := by
    rw [mul_left_comm b (half d), heckeWeights, heckeWeights,
      Real.mul_rpow (half_pos d).le (mul_pos hb ht).le, he]
    ring
  rcases i with v | ⟨v,j⟩ <;> exact hw _

variable {F} {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

theorem small_class (H : Bounds F) (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {t R : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ cost F R)
    (h : ¬ManyFull (rank F + Fintype.card S + 1) (R ^ 8)) :
    packet P e (shrink F*t) ≤ ENNReal.ofReal (16 * cost F R * t ^ (7/16 : ℝ) * dev F C t) +
      ENNReal.ofReal (penalty F) * packet P e (half (Module.finrank ℚ F)*(shrink F*t)) := by
  let B := cost F R
  let t' := half (Module.finrank ℚ F)*(shrink F*t)
  have ht' : 0 < t' := mul_pos (half_pos _) (mul_pos (shrink_pos F) ht)
  have hB : 1 ≤ B := (Real.one_le_exp_iff.mpr (by positivity)).trans hR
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
  let V := fun u : logSpace F => ∑' p : I × Grid F, ENNReal.ofReal
    (gauss (placeWeights F (heckeWeights F (scale F C * t') u)) (A.vec w p).val)
  have hm : Measurable (fun u => ENNReal.ofReal (penalty F) * V u) := by
    refine measurable_const.mul ?_
    refine Measurable.tsum ?_
    intro p
    simp only [gauss_eq]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_gaussTerm F (scale F C * t') (A.vec w p).val)).measurable
  refine (unfold_packet C A w (mul_pos (shrink_pos F) ht)).trans ?_
  refine le_trans (lintegral_mono (g := fun u =>
    ENNReal.ofReal (low t B) + ENNReal.ofReal (4 * B * t ^ (7/16 : ℝ)) *
      ENNReal.ofReal (heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) - 1) +
      ENNReal.ofReal (penalty F) * V u)
    fun u => ?_)
    ?_
  · have hBR : cost F R = 4*(R * inflation (Fintype.card (index F))) := by
      rw [card_index]; rfl
    have hb := Independent.small_grid (x := A.vec w) (ha u)
      (weight_rescale F (scale_pos F C) ht u)
      (A.eligible w hp he) H.degree ht hlt (retained H C A w ht hlt u) hR h hBR
    rw [hθ, funext (half_rescale F (scale_pos F C) (mul_pos (shrink_pos F) ht) u)] at hb
    exact hb
  · rw [lintegral_add_right _ hm, lintegral_const_mul' _ V ENNReal.ofReal_ne_top,
      unfold_packet_eq C A w ht']
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (dev_payment F C w hB ht))
    change _ ≤ ENNReal.ofReal (low t B * unitBoxVol F +
      4 * B * t ^ (7/16 : ℝ) * (2 * dev F C t))
    rw [lintegral_add_left measurable_const, setLIntegral_const, box_volume,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_tail F C w ht,
      ENNReal.ofReal_add (mul_nonneg (low_nonneg ht hr.le) (unitBoxVol_pos F).le)
        (by positivity), ENNReal.ofReal_mul (low_nonneg ht hr.le),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B * t ^ (7/16 : ℝ))]

variable (P : S → Place F) (e : I → S → ℕ)

theorem small_packets (H : Bounds F) (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ cost F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) :
    packet P e (shrink F*t) ≤ ENNReal.ofReal (16 * cost F R * t ^ (7/16 : ℝ) *
      (heckeF F t - heckeFConst F)) +
      ENNReal.ofReal (penalty F) * packet P e (half (Module.finrank ℚ F)*(shrink F*t)) := by
  let g : I → ClassGroup (𝓞 F) := fun i => (ClassGroup.mk0 (marked P (e i)))⁻¹
  have hdev : heckeF F t - heckeFConst F = ∑ C, dev F C t := by
    rw [heckeF, heckeFConst]
    simp only [dev, zeroTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  unfold packet
  rw [← Fintype.sum_fiberwise g, ← Fintype.sum_fiberwise g (fun i =>
      ray F (heckeBeta F * (Ideal.absNorm (marked P (e i)).val : ℝ)^2 *
      (half (Module.finrank ℚ F)*(shrink F*t)))),hdev, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
    intro C _
    have : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
    have : 0 < cost F R := (Real.exp_pos _).trans_le hR
    positivity),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun C _ => ?_
  let f : {i // g i = C} → S → ℕ := fun i => e i.val
  have hc (i : {i // g i = C}) :
      ClassGroup.mk0 (marked P (f i)) = (ClassGroup.mk0 (rep F C))⁻¹ := by
    rw [rep_class, ← i.property]
    simp [g, f]
  obtain ⟨A⟩ := seeds_of_class hc
  exact Independent.small_class H C A w hp (he.comp Subtype.val_injective) ht hlt hR hn

end PositiveUnits.Independent
