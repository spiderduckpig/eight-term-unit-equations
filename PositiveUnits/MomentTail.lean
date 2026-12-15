module

public import PositiveUnits.MomentEuler
public import PositiveUnits.Rate
public import Mathlib.Analysis.Convex.Jensen

/-!
# Exponential decay for the extra Mellin term

The shifted gamma factors at the complex places pay for the change of
scale and discriminant. The estimate uses only convexity between 1+2σ and 3/2 for
the shifted gamma function and an endpoint bound for the original one.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.InfinitePlace Real
open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower
open UnitDistance.Sqrt241.Numerics DedekindResidue
namespace PositiveUnits.Moment
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]

theorem log_scaled {σ : ℝ} (hs : 0 < σ) :
    log (scaled F σ) = σ * deg F * (7 * log 2) + log (factor F σ) := by
  rw [scaled, log_mul (Real.rpow_pos_of_pos (shrink_pos F) _).ne' (factor_pos F hs).ne',
    log_rpow (shrink_pos F), shrink, log_inv, log_pow, show (128:ℝ) = 2^7 by norm_num, log_pow]
  unfold deg
  push_cast
  ring

private theorem gap_three_halves {σ : ℝ} (hs : 1/16 < σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) :
    Gamma (3/2) ≤ Gamma (2*σ+1) := by
  have h0 : 0 < 2*σ := by linarith
  have hc := Real.log_le_log (by norm_num : (0:ℝ) < 1/8) (show 1/8 ≤ 2*σ by linarith)
  rw [show (8:ℝ) = 2^3 by norm_num, log_div (by norm_num) (by norm_num), log_pow, log_one] at hc
  apply (Real.log_le_log_iff (Gamma_pos_of_pos (by norm_num))
    (Gamma_pos_of_pos (by linarith))).mp
  rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq,
    log_mul (by norm_num) (Real.sqrt_pos_of_pos pi_pos).ne', log_sqrt pi_pos.le,
    log_div (by norm_num) (by norm_num), log_one, Gamma_add_one h0.ne',
    log_mul h0.ne' (Gamma_pos_of_pos h0).ne']
  push_cast at hc
  linarith only [hc, hg, Witness.Bounds.log_two_bounds.2, Witness.Bounds.log_pi_bounds.2]

private theorem shifted_bound {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) :
    log (Gamma (2*(σ+1/256))) - log (Gamma (2*σ)) ≤ -(605/10000) := by
  let x := 2*(σ+1/256)
  have hx : 0 < x := by unfold x; linarith
  have h0 : 0 < 2*σ := by linarith
  have hm := convexOn_Gamma.le_max_of_mem_Icc
    (show 2*σ+1 ∈ Set.Ioi (0:ℝ) from by change 0 < _; linarith)
    (by norm_num : (3:ℝ)/2 ∈ Set.Ioi 0)
    (show x+1 ∈ Set.Icc (2*σ+1) (3/2) from ⟨by unfold x; linarith, by unfold x; linarith⟩)
  rw [max_eq_left (gap_three_halves hs hg), Gamma_add_one hx.ne', Gamma_add_one h0.ne'] at hm
  have h : 10624/10000 * Gamma x ≤ Gamma (2*σ) := by
    apply le_of_mul_le_mul_left _ h0
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show 2*σ*(10624/10000) ≤ x by unfold x; linarith)
      (Gamma_pos_of_pos hx).le).trans hm
  have ht := log_ge_of_le_logLo (y := 10624/10000) (lo := 605/10000)
    (by norm_num) (by decide +kernel)
  push_cast at ht
  have hl := Real.log_le_log (mul_pos (by norm_num) (Gamma_pos_of_pos hx)) h
  rw [log_mul (by norm_num) (Gamma_pos_of_pos hx).ne'] at hl
  change log (Gamma x) - _ ≤ _
  linarith only [hl,ht]

private theorem shift_scalar {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) :
    1/256 * (Witness.logRD + 7 * log 2) +
      49999999/100000000 * (log (Gamma (2*(σ+1/256))) - log (Gamma (2*σ)) -
        (log 2 + log π)/128) ≤ -(1/2000) := by
  linarith only [shifted_bound hs hσ hg, hg, Witness.Bounds.logRD_bounds.2,
    Witness.Bounds.log_two_bounds.1, Witness.Bounds.log_two_bounds.2,
    Witness.Bounds.log_pi_bounds.1]

/-- Exact difference before estimating the two signatures separately. -/
theorem log_shift {σ : ℝ} (hs : 0 < σ) :
    log (scaled F (σ+1/256)) - log (scaled F σ) =
      1/256 * (log (rootDiscriminant F) + 7 * log 2) * deg F +
      nrRealPlaces F * (log (Gamma (σ+1/256)) - log (Gamma σ) - log π/256) +
      nrComplexPlaces F * (log (Gamma (2*(σ+1/256))) - log (Gamma (2*σ)) -
        (log 2 + log π)/128) := by
  rw [log_scaled F (by positivity), log_scaled F hs, log_factor F _ (by positivity),
    log_factor F _ hs, log_arch F (by positivity), log_arch F hs]
  ring

variable {F} (p : Profile F)
include p

theorem log_shift_le {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) :
    log (scaled F (σ+1/256)) - log (scaled F σ) ≤ -(1/2000)*deg F := by
  have h0 : 0 < σ := by linarith
  have hx := Gamma_strictAntiOn_Ioc
    (show σ ∈ Set.Ioc (0:ℝ) 1 from ⟨h0,by linarith⟩)
    (show σ+1/256 ∈ Set.Ioc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) (by linarith)
  have hr : log (Gamma (σ+1/256)) - log (Gamma σ) - log π/256 ≤ 0 := by
    linarith only [Real.log_le_log (Gamma_pos_of_pos (by positivity)) hx.le,
      Witness.Bounds.log_pi_bounds.1]
  have hc : log (Gamma (2*(σ+1/256))) - log (Gamma (2*σ)) - (log 2 + log π)/128 ≤ 0 := by
    linarith only [hg, shifted_bound hs hσ hg, Witness.Bounds.log_two_bounds.1,
      Witness.Bounds.log_pi_bounds.1]
  rw [log_shift F h0]
  linarith only [mul_le_mul_of_nonneg_right (shift_scalar hs hσ hg) (deg_pos F).le,
    mul_le_mul_of_nonneg_right p.disc (deg_pos F).le,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (nrRealPlaces F)) hr,
    mul_le_mul_of_nonpos_right p.complex hc]

theorem shift_le {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 1000000 ≤ deg F) :
    8 * scaled F (σ+1/256) ≤ scaled F σ := by
  have h := scaled_pos F (by linarith : 0 < σ+1/256)
  apply (Real.log_le_log_iff (by positivity) (scaled_pos F (by linarith : 0 < σ))).mp
  rw [log_mul (by norm_num) h.ne']
  linarith only [log_shift_le p hs hσ hg, hd,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

end PositiveUnits.Moment
