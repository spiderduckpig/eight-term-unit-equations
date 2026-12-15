module

public import PositiveUnits.GoodPackets
public import PositiveUnits.MomentMellin

/-!
# Mellin integration with a second copy of the marked packet

The change of variables from t to t / 2^d costs 2^(d σ). Our
discount covers this and leaves a factor at most 1/4. The comparison
at large t will use at most half of the original marked sum.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open NumberField NumberField.Units DedekindResidue MeasureTheory
open scoped Real Classical ENNReal nonZeroDivisors
namespace PositiveUnits.Independent
open Moment

variable {F : Type} [Field F] [NumberField F] {S I : Type}
    [Fintype S] [Fintype I] (P : S → Place F) (e : I → S → ℕ)

theorem second_integral {σ : ℝ} (hs : 0 < σ) :
    mellin σ (fun t => packet P e (half (Module.finrank ℚ F)*(shrink F*t))) =
      ENNReal.ofReal ((half (Module.finrank ℚ F)) ^ (-σ) * (scaled F σ * orderSum P e σ)) := by
  let b := half (Module.finrank ℚ F)
  have hb : 0 < b := half_pos _
  rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hb _).le, ← packet_scaled_integral P e hs]
  simp only [mul_left_comm (half (Module.finrank ℚ F)) (shrink F)]
  exact lintegral_Ioi_mellin_scale hb σ _ (packet_meas P e (shrink_pos F))

theorem scaled_estimate (H : Bounds F) (w : RealPlace F)
    (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (305/1000 * Module.finrank ℚ F) ≤ cost F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    scaled F σ * orderSum P e σ ≤
      16 * cost F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) +
      4 * (scaled F (σ+1/256) * orderSum P e (σ+1/256)) +
      penalty F * (half (Module.finrank ℚ F) ^ (-σ) * (scaled F σ * orderSum P e σ)) := by
  let b := half (Module.finrank ℚ F)
  have hb : 0 < b := half_pos _
  have hδ := penalty_pos F
  let η := σ+1/256
  have hy : 0 < η := by unfold η; linarith
  have hr : 0 < cost F R := (Real.exp_pos _).trans_le hR
  have hz : 0 ≤ (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re := by
    rw [dedekindZeta_real_eq F ht, Complex.ofReal_re]
    exact tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn₁ := mul_nonneg (show 0 ≤ 16*cost F R by positivity)
    (mul_nonneg (factor_pos F (by linarith : 0 < τ)).le hz)
  have hn₂ := mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg (scaled_pos F hy).le (orderSum_nn P e η))
  have hn₃ := mul_nonneg hδ.le (mul_nonneg (Real.rpow_pos_of_pos hb (-σ)).le
    (mul_nonneg (scaled_pos F hs).le (orderSum_nn P e σ)))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hn₁ hn₂) hn₃)).mp
  rw [← packet_scaled_integral P e hs, ENNReal.ofReal_add (add_nonneg hn₁ hn₂) hn₃,
    ENNReal.ofReal_add hn₁ hn₂,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16*cost F R), ← full_mellin F ht,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← packet_scaled_integral P e hy,
    ENNReal.ofReal_mul hδ.le, ← second_integral P e hs]
  unfold mellin
  have hmeas : AEMeasurable (fun t : ℝ => ENNReal.ofReal 4 *
      (ENNReal.ofReal (t ^ (η-1)) * packet P e (shrink F*t)))
      (volume.restrict (Set.Ioi 0)) :=
    aemeasurable_const.mul ((mellin_meas η).mul (packet_meas P e (shrink_pos F)))
  have hmeas' : AEMeasurable (fun t : ℝ => ENNReal.ofReal (penalty F) *
      (ENNReal.ofReal (t ^ (σ-1)) * packet P e (b*(shrink F*t))))
      (volume.restrict (Set.Ioi 0)) := by
    simp only [← mul_assoc b (shrink F)]
    exact aemeasurable_const.mul ((mellin_meas σ).mul (packet_meas P e (mul_pos hb (shrink_pos F))))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ hmeas,← lintegral_add_right' _ hmeas']
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have ht0 : 0 < t := ht'
  rcases le_or_gt t (1/4) with hlt|hlt
  · have heq : t ^ (σ - 1) * (16 * cost F R * t ^ (7/16 : ℝ)) =
        16 * cost F R * t ^ (τ - 1) := by
      rw [mul_left_comm _ (16 * cost F R), ← Real.rpow_add ht0,
        show σ - 1 + 7/16 = τ - 1 by linarith]
    refine (mul_le_mul' le_rfl
      (Independent.small_packets P e H w hp he hR hn ht0 hlt)).trans ?_
    rw [mul_add,mul_left_comm _ (ENNReal.ofReal (penalty F))]
    refine add_le_add (le_trans ?_ le_self_add) le_rfl
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * cost F R * t ^ (7/16 : ℝ)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), heq,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * cost F R), mul_assoc]
  · refine le_trans (le_trans ?_ le_add_self) le_self_add
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [show η - 1 = 1/256 + (σ-1) by unfold η; ring, Real.rpow_add ht0, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (large_rate hlt)

end PositiveUnits.Independent
