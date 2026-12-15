module

public import PositiveUnits.PhysicalEuler
public import PositiveUnits.MixRate

/-!
# The new price per rank and the budget for short relations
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

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

open Independent

theorem budget_bound (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {l R : ℝ} (hl : 0.04403 ≤ l) (he : R = exp (l * slots F W)) :
    exp (314/1000 * Module.finrank ℚ F) ≤ budget F R := by
  rw [budget,he,boost,← exp_add]
  apply Real.exp_le_exp.mpr
  change 314/1000 * deg F ≤ l * slots F W + 0.28102 * deg F
  linarith only [Mix.slots_lb W p, deg_pos F,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (slots F W))]

private theorem log_budget (F : Type) [Field F] [NumberField F] {R : ℝ} (hr : 0 < R) :
    log (budget F R) = log R + 0.28102 * deg F := by
  rw [budget, boost, log_mul hr.ne' (exp_pos _).ne', log_exp]
  rfl

theorem using_physical (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {σ z l a : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 10000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (q : Prices σ)
    (hl0 : 0.04403 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-PositiveUnits.price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤
      σ * (7*log 2) - 0.28102) :
    ManyFull (slots F W) (a ^ slots F W) := by
  have hd' : 1000000 ≤ deg F := by linarith
  refine of_estimate_with W p Full hs (by linarith) hr hc hm hd' hz (by linarith) hl ha hb hδ ?_
  intro w R hR hReq hn
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := Physical.euler_bound (marks F W) p (bounds_of_profile p hd)
    w (marks_inj F W) (budget_bound W p hl0 hReq) hn hs0 ht rfl q
    (correction_shift p hs hσ hg hd q) hσ
  have ha := scaled_pos F hs0
  have hb := factor_pos F (show 0 < σ + 7/16 by linarith)
  have heul := euler_pos (marks F W) hs0
  have hr0 : 0 < budget F R := mul_pos (zero_lt_one.trans_le hR) (boost_pos _)
  have hζ : 0 < (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
    by_contra! hbad
    exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hb.le hbad)))) (mul_pos ha heul)
  have hl := Real.log_le_log (mul_pos ha heul) he
  rw [log_mul ha.ne' heul.ne', log_mul (by positivity) (mul_pos hb hζ).ne',
    log_mul (by norm_num) hr0.ne', log_mul hb.ne' hζ.ne', log_scaled F hs0,
    log_budget F (zero_lt_one.trans_le hR), show (128:ℝ) = 2^7 by norm_num, log_pow] at hl
  rw [show ((7:ℕ) : ℝ) = 7 by norm_num] at hl
  linarith only [hl, Witness.Bounds.log_two_bounds.2]

end PositiveUnits.Physical
