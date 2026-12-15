module

public import PositiveUnits.MixEuler
public import PositiveUnits.GoodRate

/-!
# Rate condition for the mixed estimate

Even the prime norm 2401 alone, together with the unit rank, accounts
for at least three generators per four dimensions. This covers the
independence error in both applications.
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
open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

namespace PositiveUnits.Mix

open Moment Independent

theorem slots_lb (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F) :
    3/4 * deg F ≤ (slots F W:ℝ) := by
  have hq : 1/4 ≤ normalizedPrimeNormCount F 2401 := p.lower 2
  have hw : 2399 ∈ window W := by
    rw [window,mem_range]
    have := W.large
    omega
  have hl := Finset.single_le_sum (f := fun n => (primeNormCount F (n+2):ℝ))
    (fun n _ => Nat.cast_nonneg _) hw
  simp only [count_mul] at hl
  rw [slots_eq W p, Finset.sum_mul]
  change normalizedPrimeNormCount F 2401 * deg F ≤ _ at hl
  linarith only [deg_eq F, Nat.cast_nonneg (α := ℝ) (nrRealPlaces F),
    hl, mul_le_mul_of_nonneg_right hq (deg_pos F).le]

theorem budget_bound (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {l R : ℝ} (hl : 0.04233 ≤ l) (he : R = exp (l * slots F W)) :
    exp (305/1000 * Module.finrank ℚ F) ≤ budget F R := by
  rw [budget,he,boost,← exp_add]
  apply Real.exp_le_exp.mpr
  change 305/1000 * deg F ≤ l * slots F W + 0.2826 * deg F
  linarith only [slots_lb W p, deg_pos F,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (slots F W))]

private theorem log_budget (F : Type) [Field F] [NumberField F] {R : ℝ} (hr : 0 < R) :
    log (budget F R) = log R + 0.2826 * deg F := by
  rw [budget, boost, log_mul hr.ne' (exp_pos _).ne', log_exp]
  rfl

theorem using_mix (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {σ z l a : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 10000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (hc₀ : 1 < ratio false σ) (hc₁ : ratio false (σ+1/256) < 1.0003)
    (hl0 : 0.04233 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-PositiveUnits.price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤
      σ * (7*log 2) - 0.2826) :
    ManyFull (slots F W) (a ^ slots F W) := by
  have hd' : 1000000 ≤ deg F := by linarith
  refine of_estimate_with W p Full hs (by linarith) hr hc hm hd' hz (by linarith) hl ha hb hδ ?_
  intro w R hR hReq hn
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := Mix.euler_bound (marks F W) p (bounds_of_profile p hd)
    w (marks_inj F W) (budget_bound W p hl0 hReq) hn hs0 ht rfl hc₀
    (correction_shift p hs hσ hg hd hc₁) hσ
    (by linarith only [Witness.Bounds.log_two_bounds.2])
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


end PositiveUnits.Mix
