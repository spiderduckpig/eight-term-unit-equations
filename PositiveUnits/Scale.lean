module

public import PositiveUnits.Finite

/-!
# Matching the two Mellin parameters

At small t the eighth-moment bound suffices. Its additive constant will
be paid for by theta inversion after averaging over the logarithmic box.
At large t we can omit the origin from the outset.
-/
@[expose] public section
noncomputable section
open scoped Classical ENNReal
namespace PositiveUnits
open Finset MeasureTheory

set_option maxHeartbeats 800000

def low (t R : ℝ) : ℝ := if t ≤ 1 / 4 then R * (1 + Real.sqrt t) / t ^ (1/16 : ℝ) else 0

theorem low_nonneg {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) : 0 ≤ low t R := by
  unfold low
  split <;> positivity

private theorem young_eight {X R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (h : X^8 ≤ R^8 * B) : X ≤ R * (1 + B) := by
  rcases le_or_gt X R with hx | hx
  · exact hx.trans (by nlinarith)
  have hl : R ^ 7 * X ≤ X ^ 8 := by
    rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hx.le 7) (hR.trans hx).le
  have h' : X ≤ R * B := by
    apply le_of_mul_le_mul_left _ (pow_pos hR 7)
    exact hl.trans (h.trans_eq (by ring))
  linarith

theorem match_scales_of_large {Z D R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t)
    (hd : 0 ≤ D) (hZ : 1/4 < t → Z ≤ D) (h : Z ^ 8 ≤ R ^ 8 * (D + 1)) :
    Z ≤ low t R + (4 * R * t ^ (7/16 : ℝ)) * D := by
  have hr : 0 < R := by linarith
  unfold low
  split
  · have ha : 0 < t ^ (1/16 : ℝ) := by positivity
    have hs : (t ^ (1/16 : ℝ)) ^ 8 = Real.sqrt t := by
      rw [← Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
      norm_num
    have hs' : t ^ (7/16 : ℝ) * t ^ (1/16 : ℝ) = Real.sqrt t := by
      rw [← Real.rpow_add ht, Real.sqrt_eq_rpow]
      norm_num
    have hy : (Z * t ^ (1/16 : ℝ)) ^ 8 ≤ R ^ 8 * (Real.sqrt t * (D+1)) := by
      rw [mul_pow, hs, mul_comm (Real.sqrt t), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    have hh := young_eight hr (by positivity) hy
    apply le_of_mul_le_mul_right _ ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', mul_right_comm _ D, mul_assoc (4 * R), hs']
    linarith [show 0 ≤ R * Real.sqrt t * D by positivity]
  · rename_i ht'
    have hb : 1 / 4 ≤ t ^ (7/16 : ℝ) := by
      rcases le_total t 1 with ht1|ht1
      · exact (le_of_not_ge ht').trans (Real.self_le_rpow_of_le_one
          ht.le ht1 (by norm_num))
      · exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
          (Real.one_le_rpow ht1 (by norm_num))
    rw [zero_add]
    exact (hZ (lt_of_not_ge ht')).trans (le_mul_of_one_le_left hd (by nlinarith))

/-- At t ≤ 1/4, C ≤ √t (D+C) implies C ≤ 2 √t D. -/
theorem pay_constant {C D t R : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 0 < t)
    (hR : 0 ≤ R) (hinv : C ≤ Real.sqrt t * (D + C)) :
    low t R * C ≤ 4 * R * t ^ (7/16 : ℝ) * D := by
  unfold low
  split
  · rename_i ha
    have hs : Real.sqrt t ≤ 1/2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
    have hb : (1 + Real.sqrt t) * C ≤ 4 * Real.sqrt t * D := by
      nlinarith [Real.sqrt_nonneg t, mul_nonneg (Real.sqrt_nonneg t) hd]
    have he : t ^ (7/16 : ℝ) * t ^ (1/16 : ℝ) = Real.sqrt t := by
      rw [← Real.rpow_add ht, Real.sqrt_eq_rpow]
      norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_right_comm _ D,
      mul_assoc (4 * R), he]
    linarith [mul_le_mul_of_nonneg_left hb hR]
  · rw [zero_mul]
    positivity

theorem lower_sum {α β : Type*} [MeasurableSpace β] {μ : Measure β}
    (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

theorem lower_tsum {α β : Type*} [MeasurableSpace β] {μ : Measure β}
    (f : α → β → ℝ≥0∞) :
    (∑' i, ∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (lower_sum s f).trans ?_
  exact lintegral_mono fun x => ENNReal.sum_le_tsum s

/-- A bound valid simultaneously for the whole infinite grid of unit multiples. -/
theorem grid_bound {ι α : Type*} [Fintype ι]
    {L : Submodule ℤ (EuclideanSpace ℝ ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hx : Admissible x r) {t R : ℝ} (ht : 0 < t) (hR : 1 ≤ R) (h : ¬Many 8 r (R ^ 8)) :
    (∑' a, ENNReal.ofReal (gauss c (x a).val)) ≤
      ENNReal.ofReal (low t R) + ENNReal.ofReal (4 * R * t ^ (7/16 : ℝ)) *
        ENNReal.ofReal (theta L c - 1) := by
  have hr : 0 < R := by linarith
  have hd := sub_nonneg.mpr (theta_one_le hc L)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (low_nonneg ht hr.le)
    (mul_nonneg (by positivity) hd), ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (gauss_pos _ _).le),
    ← Finset.sum_attach]
  have hh := hx.comp (fun a : s => a.val) Subtype.val_injective
  apply ENNReal.ofReal_le_ofReal
  apply match_scales_of_large hR ht hd (fun _ => sum_le_tail hc hh)
  rw [sub_add_cancel]
  exact sum_pow_le_theta hc hh h

end PositiveUnits
