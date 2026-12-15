module

public import PositiveUnits.UniformInput
public import PositiveUnits.UniformEuler

/-!
# Convert the four-term Mellin bound into a rate per degree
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

namespace PositiveUnits.Uniform

open Moment
open Mix (one whereAt at_place sum_by_place)

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open Independent

variable {F : Type} [Field F] [NumberField F]

private theorem budget_lb (F : Type) [Field F] [NumberField F] {l : ℝ} (hl : 0.018 ≤ l) :
    exp (464/1000 * Module.finrank ℚ F) ≤ budget F (exp (l * deg F)) := by
  rw [budget,boost,← exp_add]
  apply exp_le_exp.mpr
  change 464/1000 * deg F ≤ l * deg F + 0.450277 * deg F
  linarith only [deg_pos F,mul_le_mul_of_nonneg_right hl (deg_pos F).le]

theorem estimate {u : Finset (pool F)} (p : Profile F) (w : RealPlace F)
    {σ l : ℝ} (v : Input σ) (hd : 10000000 ≤ deg F) (hu : Ranked u)
    (hk : 0.287 * deg F ≤ u.card) (hl : 0.018 ≤ l)
    (hn : ¬ManyFull (rank F + u.card + 1) (exp (l * deg F)^8)) :
    log (factor F σ) + log (euler (marked u) σ) +
        (σ * (7*log 2) + 0.170772 - 0.450277) * deg F ≤
      16 + l * deg F + log (factor F (σ+7/16)) +
        log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
  have hs0 : 0 < σ := by linarith only [v.old.lo]
  have ht : 1 < 2 * (σ + 7/16) := by linarith only [v.old.lo]
  have he := euler_bound p (bounds_of_profile p hd)
    w hu hk (budget_lb F hl) hn v.old.lo ht rfl v.old.hi v.old.gamma v.arch v.shift
  have ha := scaled_pos F hs0
  have hb := factor_pos F (show 0 < σ + 7/16 by linarith)
  have heul := euler_pos (marked u) hs0
  have hc := common_pos F
  have hr0 : 0 < budget F (exp (l * deg F)) := mul_pos (exp_pos _) (boost_pos _)
  have hζ : 0 < (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
    by_contra! hbad
    exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hb.le hbad)))) (mul_pos hc (mul_pos ha heul))
  have hlog := Real.log_le_log (mul_pos hc (mul_pos ha heul)) he
  have heq : log (budget F (exp (l * deg F))) = l * deg F + 0.450277 * deg F := by
    rw [budget,boost,log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    rfl
  rw [log_mul hc.ne' (mul_pos ha heul).ne',log_mul ha.ne' heul.ne',
    log_mul (by positivity) (mul_pos hb hζ).ne',log_mul (by norm_num) hr0.ne',
    log_mul hb.ne' hζ.ne',log_scaled F hs0,heq,common,log_exp,
    show (128:ℝ) = 2^7 by norm_num,log_pow] at hlog
  rw [show ((7:ℕ) : ℝ) = 7 by norm_num] at hlog
  linarith only [hlog,Witness.Bounds.log_two_bounds.2]

theorem count {u : Finset (pool F)} (p : Profile F) {σ l b : ℝ} (v : Input σ)
    (hd : 1000000000 ≤ deg F) (hu : Ranked u) (hk : 0.287 * deg F ≤ u.card)
    (hm : (net σ + b)*deg F ≤ log (euler (marked u) σ) -
        log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re)
    (hl : 0.018 ≤ l) (hr : l ≤ 0.053205 + b) :
    ManyFull (rank F + u.card + 1) (exp (l * deg F)^8) := by
  have hs0 : 0 < σ := by linarith only [v.old.lo]
  by_contra hn
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp p.realPlace
  have he := estimate p w v (by linarith only [hd]) hu hk hl hn
  have hx := mul_lt_mul_of_pos_right v.gain (deg_pos F)
  unfold coreGain at hx
  unfold net at hm
  linarith only [he,hm,hx,log_ratio F hs0,hd,
    mul_le_mul_of_nonneg_right hr (deg_pos F).le,
    mul_le_mul_of_nonneg_right p.complex v.old.complex.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)) v.old.real.le,
    mul_le_mul_of_nonneg_left p.disc (deg_pos F).le]

end PositiveUnits.Uniform
