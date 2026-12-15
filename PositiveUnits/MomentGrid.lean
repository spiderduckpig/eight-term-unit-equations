module

public import PositiveUnits.MomentBound
public import PositiveUnits.Scale
public import PositiveUnits.Mellin

/-!
# A shifted theta estimate at the small scales

Write d for the absolute degree. Replacing t by t / 128^d in the input
weights gives exactly the factor of 128 between the two Gaussians.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.InfinitePlace NumberField.mixedEmbedding
open DedekindResidue MeasureTheory
open scoped Classical nonZeroDivisors Real ENNReal

namespace PositiveUnits.Moment

theorem small_grid {ι α : Type*} [Fintype ι]
    {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c c' : ι → ℝ} (hc : ∀ i, 0 < c i) (hc' : ∀ i, 128*c i = c' i)
    (hx : Admissible x r) {t R B : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (hB : 1 ≤ B)
    (h : ¬Many 8 r (R ^ 8)) (hBR : B = R * inflation (Fintype.card ι)) :
    (∑' a, ENNReal.ofReal (gauss c (x a).val)) ≤
      ENNReal.ofReal (low t B) + ENNReal.ofReal (4 * B * t ^ (7/16 : ℝ)) *
        ENNReal.ofReal (theta L c' - 1) := by
  have hr : 0 < B := by linarith
  have hp (i) : 0 < c' i := (mul_pos (by norm_num) (hc i)).trans_eq (hc' i)
  have hd := sub_nonneg.mpr (theta_one_le hp L)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (low_nonneg ht hr.le)
    (mul_nonneg (by positivity) hd), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (gauss_pos _ _).le), ← Finset.sum_attach]
  have hh := hx.comp (fun a : s => a.val) Subtype.val_injective
  apply ENNReal.ofReal_le_ofReal
  apply match_scales_of_large hB ht hd (by intro h'; linarith)
  rw [sub_add_cancel, hBR, ← show (fun i => 128*c i) = c' from funext hc']
  exact finite_bound hc hh h

variable (F : Type) [Field F] [NumberField F]

def shrink := ((128:ℝ) ^ Module.finrank ℚ F)⁻¹
def amplify (R : ℝ) := R * inflation (Module.finrank ℚ F)

theorem shrink_pos : 0 < shrink F := by unfold shrink; positivity

theorem amplify_ge {R : ℝ} (hR : 1 ≤ R) : 1 ≤ amplify F R :=
  one_le_mul_of_one_le_of_one_le hR (one_le_inflation _)

theorem card_index : Fintype.card (index F) = Module.finrank ℚ F := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact card_add_two_mul_card_eq_rank F

theorem weight_rescale {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (u : logSpace F)
    (i : index F) :
    128 * placeWeights F (heckeWeights F (b*(shrink F*t)) u) i =
      placeWeights F (heckeWeights F (b*t) u) i := by
  have hp : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have he : (shrink F) ^ (1/(Module.finrank ℚ F : ℝ)) = (128:ℝ)⁻¹ := by
    rw [shrink, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_one_div, div_self hp.ne', Real.rpow_one]
  have hw (v : InfinitePlace F) : 128 * heckeWeights F (b*(shrink F*t)) u v =
      heckeWeights F (b*t) u v := by
    rw [mul_left_comm b (shrink F), heckeWeights, heckeWeights,
      Real.mul_rpow (shrink_pos F).le (mul_pos hb ht).le, he]
    ring
  rcases i with v | ⟨v,j⟩ <;> exact hw _

variable {F} {S I : Type} [Fintype S] [Fintype I]
variable {P : S → Place F} {e : I → S → ℕ}

theorem small_class (C : ClassGroup (𝓞 F)) (A : Seeds P (rep F C) e)
    (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {t R : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) (hR : 1 ≤ R)
    (h : ¬Many 8 (rank F + Fintype.card S + 1) (R ^ 8)) :
    packet P e (shrink F*t) ≤ ENNReal.ofReal (16 * amplify F R * t ^ (7/16 : ℝ) * dev F C t) := by
  let B := amplify F R
  have hB := amplify_ge F hR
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
  refine (unfold_packet C A w (mul_pos (shrink_pos F) ht)).trans ?_
  refine le_trans (lintegral_mono (g := fun u =>
    ENNReal.ofReal (low t B) + ENNReal.ofReal (4 * B * t ^ (7/16 : ℝ)) *
      ENNReal.ofReal (heckeTheta F (classRep F C) (heckeWeights F (scale F C * t) u) - 1))
    fun u => ?_)
    (le_trans ?_ (ENNReal.ofReal_le_ofReal (dev_payment F C w hB ht)))
  · have hBR : amplify F R = R * inflation (Fintype.card (index F)) := by
      rw [card_index]; rfl
    have hb := small_grid (ha u) (weight_rescale F (scale_pos F C) ht u)
      (A.admissible w hp he) ht hlt hB h hBR
    rw [hθ] at hb
    exact hb
  · change _ ≤ ENNReal.ofReal (low t B * unitBoxVol F +
      4 * B * t ^ (7/16 : ℝ) * (2 * dev F C t))
    rw [lintegral_add_left measurable_const, setLIntegral_const, box_volume,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_tail F C w ht,
      ENNReal.ofReal_add (mul_nonneg (low_nonneg ht hr.le) (unitBoxVol_pos F).le)
        (by positivity), ENNReal.ofReal_mul (low_nonneg ht hr.le),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B * t ^ (7/16 : ℝ))]

variable (P : S → Place F) (e : I → S → ℕ)

theorem small_packets (w : RealPlace F) (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R^8))
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ 1/4) :
    packet P e (shrink F*t) ≤ ENNReal.ofReal (16 * amplify F R * t ^ (7/16 : ℝ) *
      (heckeF F t - heckeFConst F)) := by
  let g : I → ClassGroup (𝓞 F) := fun i => (ClassGroup.mk0 (marked P (e i)))⁻¹
  have hdev : heckeF F t - heckeFConst F = ∑ C, dev F C t := by
    rw [heckeF, heckeFConst]
    simp only [dev, zeroTerm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
  unfold packet
  rw [← Fintype.sum_fiberwise g, hdev, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by
    intro C _
    have : 0 ≤ dev F C t := heckeGClass_dev_nonneg F C ht
    have : 0 < amplify F R := zero_lt_one.trans_le (amplify_ge F hR)
    positivity)]
  refine Finset.sum_le_sum fun C _ => ?_
  let f : {i // g i = C} → S → ℕ := fun i => e i.val
  have hc (i : {i // g i = C}) :
      ClassGroup.mk0 (marked P (f i)) = (ClassGroup.mk0 (rep F C))⁻¹ := by
    rw [rep_class, ← i.property]
    simp [g, f]
  obtain ⟨A⟩ := seeds_of_class hc
  exact small_class C A w hp (he.comp Subtype.val_injective) ht hlt hR hn

end PositiveUnits.Moment
