module

public import PositiveUnits.MomentTail

/-!
# Comparing the scaled Euler factors

At σ = 1/16 the change of scale pays 7 (log 2)/16 per degree. After
subtracting 0.2863 for the moment bound the remainder finances the
increase in log price from 0.0348 to 0.05485 per generator.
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

theorem base_log : log ((15508:ℝ)/10000) ≤ 8*(1097/20000) := by
  have h := log_le_of_logHi_le (y := 15508/10000) (hi := 4388/10000)
    (by norm_num) (by decide +kernel)
  push_cast at h
  linarith

private theorem bonus {σ : ℝ} (hs : 1/16 < σ) :
    (1097/20000-price) * (50000001 / 100000000 + baseDensity) ≤
      σ * (7*log 2) - 2863/10000 := by
  have h := mul_le_mul_of_nonneg_right hs.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold price baseDensity
  linarith only [h, Witness.Bounds.log_two_bounds.1]

private theorem log_amplify (F : Type) [Field F] [NumberField F] {R : ℝ} (hr : 0 < R) :
    log (amplify F R) = log R + 2863/10000 * deg F := by
  rw [amplify, inflation, log_mul hr.ne' (exp_pos _).ne', log_exp]
  rfl

theorem using_moment (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {σ z l a : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 1000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (hl0 : 0 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤
      σ * (7*log 2) - 2863/10000) :
    Many 8 (slots F W) (a ^ slots F W) := by
  refine of_estimate W p hs (by linarith) hr hc hm hd hz hl0 hl ha hb hδ ?_
  intro w R hR hn
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := euler_bound (marks F W) w (marks_inj F W) hR hn hs0 ht rfl (shift_le p hs hσ hg hd)
  have ha := scaled_pos F hs0
  have hb := factor_pos F (show 0 < σ + 7/16 by linarith)
  have heul := euler_pos (marks F W) hs0
  have hr0 : 0 < amplify F R := zero_lt_one.trans_le (amplify_ge F hR)
  have hζ : 0 < (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
    by_contra! hbad
    exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hb.le hbad)))) (mul_pos ha heul)
  have hl := Real.log_le_log (mul_pos ha heul) he
  rw [log_mul ha.ne' heul.ne', log_mul (by positivity) (mul_pos hb hζ).ne',
    log_mul (by norm_num) hr0.ne', log_mul hb.ne' hζ.ne', log_scaled F hs0,
    log_amplify F (zero_lt_one.trans_le hR), show (32:ℝ) = 2^5 by norm_num, log_pow] at hl
  rw [show ((5:ℕ) : ℝ) = 5 by norm_num] at hl
  linarith only [hl, Witness.Bounds.log_two_bounds.2]

theorem of_profile {F : Type} [Field F] [NumberField F] (p : Profile F)
    {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 1000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F basicCut (2*(σ+7/16)) < 6/10^6) :
    Many 8 (slots F basicCut) (((15508:ℝ)/10000) ^ slots F basicCut) := by
  refine using_moment basicCut p hs hσ hr hc hm hg hd hz (l := 1097/20000) (by norm_num)
    (affordable_basic (by norm_num) (by linarith) (by linarith)) (by norm_num) base_log ?_
  simpa only [sub_self, add_zero] using bonus hs

end PositiveUnits.Moment
