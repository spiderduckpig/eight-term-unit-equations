module

public import PositiveUnits.PhysicalPackets
public import PositiveUnits.GoodMellin

/-!
# The Mellin comparison with three unshifted error terms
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

open UnitDistance.NumberFieldAnalysis
open Independent hiding discount discount_pos

variable {F : Type} [Field F] [NumberField F] {S I : Type}
    [Fintype S] [Fintype I] (P : S → Place F) (e : I → S → ℕ)

theorem scaled_estimate (p : Profile F) (hLayer : Bounds F) (w : RealPlace F)
    (hp : Function.Injective P) (he : Function.Injective e)
    {R : ℝ} (hR : Real.exp (314/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    ((HK 2).correction F σ * scaled F σ) * orderSum P e σ ≤
      16 * (2 * budget F R) * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) +
      4 * (((HK 2).correction F (σ+1/256) * scaled F (σ+1/256)) * orderSum P e (σ+1/256)) +
      gate (Module.finrank ℚ F) * (((HK 1).correction F σ * scaled F σ) * orderSum P e σ) +
      delta (Module.finrank ℚ F) * (((H 3).correction F σ * scaled F σ) * orderSum P e σ) +
      1/4 * (((H 4).correction F σ * scaled F σ) * orderSum P e σ) := by
  have hγ := gate_pos (Module.finrank ℚ F)
  have hδ := delta_pos (Module.finrank ℚ F)
  let η := σ+1/256
  have hy : 0 < η := by unfold η; linarith
  have hr : 0 < budget F R := (Real.exp_pos _).trans_le hR
  have hz : 0 ≤ (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re := by
    rw [dedekindZeta_real_eq F ht, Complex.ofReal_re]
    exact tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn₁ := mul_nonneg (show 0 ≤ 16*(2 * budget F R) by positivity)
    (mul_nonneg (factor_pos F (by linarith : 0 < τ)).le hz)
  have hn₂ := mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (mul_nonneg (mul_pos ((HK 2).correction_pos F η) (scaled_pos F hy)).le (orderSum_nn P e η))
  have hx {ι : Type} [Fintype ι] [Nonempty ι] (D : Blend ι) :=
    mul_nonneg (mul_pos (D.correction_pos F σ) (scaled_pos F hs)).le (orderSum_nn P e σ)
  have hn₃ := mul_nonneg hγ.le (hx (HK 1))
  have hn₄ := mul_nonneg hδ.le (hx (H 3))
  have hn₅ := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (hx (H 4))
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg hn₁ hn₂) hn₃) hn₄) hn₅)).mp
  rw [← (HK 2).blended_integral P e hs,
    ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hn₁ hn₂) hn₃) hn₄) hn₅,
    ENNReal.ofReal_add (add_nonneg (add_nonneg hn₁ hn₂) hn₃) hn₄,
    ENNReal.ofReal_add (add_nonneg hn₁ hn₂) hn₃, ENNReal.ofReal_add hn₁ hn₂,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16*(2 * budget F R)), ← full_mellin F ht,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← (HK 2).blended_integral P e hy,
    ENNReal.ofReal_mul hγ.le, ← (HK 1).blended_integral P e hs,
    ENNReal.ofReal_mul hδ.le, ← (H 3).blended_integral P e hs,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4), ← (H 4).blended_integral P e hs]
  unfold mellin
  have hm {ι : Type} [Fintype ι] (D : Blend ι) (x u : ℝ) :
      AEMeasurable (fun t : ℝ => ENNReal.ofReal x *
        (ENNReal.ofReal (t ^ (u-1)) * D.blended P e t)) (volume.restrict (Set.Ioi 0)) :=
    aemeasurable_const.mul ((mellin_meas u).mul (D.blended_meas P e))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (hm (HK 2) 4 η),
    ← lintegral_add_right' _ (hm (HK 1) (gate (Module.finrank ℚ F)) σ),
    ← lintegral_add_right' _ (hm (H 3) (delta (Module.finrank ℚ F)) σ),
    ← lintegral_add_right' _ (hm (H 4) (1/4) σ)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have ht0 : 0 < t := ht'
  rcases le_or_gt t (1/4) with hlt|hlt
  · have heq : t ^ (σ - 1) * (16 * (2 * budget F R) * t ^ (7/16 : ℝ)) =
        16 * (2 * budget F R) * t ^ (τ - 1) := by
      rw [mul_left_comm _ (16 * (2 * budget F R)), ← Real.rpow_add ht0,
        show σ - 1 + 7/16 = τ - 1 by linarith]
    refine (mul_le_mul' le_rfl
      (Physical.small_packets P e p hLayer w hp he hR hn ht0 hlt)).trans ?_
    rw [mul_add,mul_left_comm _ (ENNReal.ofReal (1/4))]
    refine add_le_add ?_ le_rfl
    rw [mul_add,mul_left_comm _ (ENNReal.ofReal (delta (Module.finrank ℚ F)))]
    refine add_le_add ?_ le_rfl
    rw [mul_add,mul_left_comm _ (ENNReal.ofReal (gate (Module.finrank ℚ F)))]
    refine add_le_add (le_trans ?_ le_self_add) le_rfl
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (2 * budget F R) * t ^ (7/16 : ℝ)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), heq,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * (2 * budget F R)), mul_assoc]
  · refine le_trans (le_trans (le_trans (le_trans ?_ le_add_self) le_self_add) le_self_add) le_self_add
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [show η - 1 = 1/256 + (σ-1) by unfold η; ring, Real.rpow_add ht0, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (large_rate hlt)

end PositiveUnits.Physical
