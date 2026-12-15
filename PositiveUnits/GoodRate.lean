module

public import PositiveUnits.GoodEuler
public import PositiveUnits.MomentRate
public import PositiveUnits.Descent

/-!
# The independent solutions have the same exponential rate

The profile supplies the height bound as well as the discriminant
bound. The rank is at least half the degree. With either of the two
prices this gives enough room for the cost of removing relations.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.InfinitePlace Real
open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower
open UnitDistance.Sqrt241.Numerics DedekindResidue
namespace PositiveUnits.Independent
open Moment
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem height_of_profile {F : Type} [Field F] [NumberField F] (p : Profile F) :
    HeightGap F := by
  have hd : 1/4 ≤ normalizedPrimeNormCount F 2401 := p.lower 2
  refine height_gap (fun i : PrimeNormFiber F 2401 => i.val.asIdeal)
    (fun _ _ h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
    (fun i => i.val.isMaximal) (fun i => i.property) ?_
  have he : deg F ≤ 4 * (primeNormCount F 2401:ℝ) := by
    rw [count_mul]
    linarith only [mul_le_mul_of_nonneg_right hd (deg_pos F).le]
  simp only [primeNormCount,Nat.card_eq_fintype_card,deg] at he
  exact_mod_cast he

theorem bounds_of_profile {F : Type} [Field F] [NumberField F] (p : Profile F)
    (hd : 10000000 ≤ deg F) : Bounds F := by
  refine ⟨hd,?_,height_of_profile p⟩
  change absoluteDiscriminant F ≤ 96 ^ Module.finrank ℚ F
  apply (Real.log_le_log_iff (absoluteDiscriminant_pos F) (by positivity)).mp
  have hh := p.disc.trans logRD_lt_96.le
  rw [tv_log_rootDiscriminant] at hh
  rw [log_pow, mul_comm]
  exact (div_le_iff₀ (deg_pos F)).mp hh

theorem cost_bound (F : Type) [Field F] [NumberField F] (W : Cutoff)
    {l R : ℝ} (hl : 3847/100000 ≤ l) (he : R = exp (l * slots F W)) :
    exp (305/1000 * Module.finrank ℚ F) ≤ cost F R := by
  have hh : (Module.finrank ℚ F:ℝ) ≤ 2 * slots F W := by exact_mod_cast slots_ge F W
  rw [cost,amplify,he,inflation,← exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4))
  apply Real.exp_le_exp.mpr
  linarith only [hh, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ F),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (slots F W))]

private theorem log_amplify (F : Type) [Field F] [NumberField F] {R : ℝ} (hr : 0 < R) :
    log (amplify F R) = log R + 2863/10000 * deg F := by
  rw [amplify, inflation, log_mul hr.ne' (exp_pos _).ne', log_exp]
  rfl

theorem using_independent (W : Cutoff) {F : Type} [Field F] [NumberField F] (p : Profile F)
    {σ z l a : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hr : 0 < realGain σ) (hc : 0 < complexGain σ) (hm : 1/50000 < margin σ)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 10000000 ≤ deg F)
    (hz : log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re / deg F -
      windowCost F W (2*(σ+7/16)) < z)
    (hl0 : 3847/100000 ≤ l) (hl : Affordable W l σ) (ha : 0 < a) (hb : log a ≤ 8*l)
    (hδ : (l-price) * (50000001 / 100000000 + baseDensity) + (z - 6/10^6) ≤
      σ * (7*log 2) - 2863/10000) :
    ManyFull (slots F W) (a ^ slots F W) := by
  have hd' : 1000000 ≤ deg F := by linarith
  refine of_estimate_with W p Full hs (by linarith) hr hc hm hd' hz (by linarith) hl ha hb hδ ?_
  intro w R hR hReq hn
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := Independent.euler_bound (marks F W) (bounds_of_profile p hd)
    w (marks_inj F W) (cost_bound F W hl0 hReq) hn hs0 ht rfl (shift_le p hs hσ hg hd') hσ
    (by linarith only [Witness.Bounds.log_two_bounds.2])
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
    log_amplify F (zero_lt_one.trans_le hR), show (256:ℝ) = 2^8 by norm_num, log_pow] at hl
  rw [show ((8:ℕ) : ℝ) = 8 by norm_num] at hl
  linarith only [hl, Witness.Bounds.log_two_bounds.2]

end PositiveUnits.Independent
