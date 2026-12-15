module

public import PositiveUnits.UniformMellin
public import PositiveUnits.UniformCosts
public import PositiveUnits.GoodEuler
public import PositiveUnits.UniformChoice

/-!
# Use the shift of the full Euler product

Take both limits before charging the shifted cross term. This retains
the gain from the small norms among the selected primes.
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

open UnitDistance.NumberFieldAnalysis
open Independent

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

theorem infinite_estimate (p : Profile F) (hLayer : Bounds F) (w : RealPlace F)
    (hp : Function.Injective P)
    {R : ℝ} (hR : Real.exp (464/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (R^8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    (HK.correction F σ * scaled F σ) * euler P σ ≤
      16 * (2 * budget F R) * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) +
      4 * ((HK.correction F (σ+1/256) * scaled F (σ+1/256)) * euler P (σ+1/256)) +
      gate (Module.finrank ℚ F) * ((K.correction F σ * scaled F σ) * euler P σ) +
      delta (Module.finrank ℚ F) * ((H.correction F σ * scaled F σ) * euler P σ) +
      1/4 * ((HH.correction F σ * scaled F σ) * euler P σ) := by
  have h1 := tendsto_box P hs
  have h2 := tendsto_box P (show 0 < σ+1/256 by positivity)
  refine le_of_tendsto_of_tendsto (h1.const_mul _) ((((tendsto_const_nhds.add
    ((h2.const_mul _).const_mul _)).add ((h1.const_mul _).const_mul _)).add
    ((h1.const_mul _).const_mul _)).add ((h1.const_mul _).const_mul _)) ?_
  filter_upwards with N
  simp only [box_expansion]
  exact scaled_estimate P cut p hLayer w hp (cut_inj N) hR hn hs ht hst

variable {P}

theorem shift_paid (p : Profile F) {σ : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 10000000 ≤ deg F)
    (q : Prices σ) (hsav : (0.035*0.287 + 0.009*(3/32)) * deg F ≤
      log (euler P σ) - log (euler P (σ+1/256))) :
    16 * ((HK.correction F (σ+1/256) * scaled F (σ+1/256)) * euler P (σ+1/256)) ≤
      common F * (scaled F σ * euler P σ) := by
  have hs0 : 0 < σ := by linarith
  have hu : 0 < σ+1/256 := by positivity
  have ha := scaled_pos F hs0
  have hb := euler_pos P hs0
  have hc := HK.correction_pos F (σ+1/256)
  have hd' := scaled_pos F hu
  have he := euler_pos P hu
  apply (Real.log_le_log_iff (by positivity)
    (mul_pos (common_pos F) (mul_pos ha hb))).mp
  rw [log_mul (by norm_num) (by positivity),log_mul (mul_pos hc hd').ne' he.ne',
    log_mul hc.ne' hd'.ne',log_mul (common_pos F).ne' (mul_pos ha hb).ne',
    log_mul ha.ne' hb.ne',common,log_exp]
  linarith only [hd,hsav,shift_correction F q,log_shift_le p hs hσ hg,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem euler_bound {u : Finset (pool F)} (p : Profile F) (hLayer : Bounds F)
    (w : RealPlace F) (hu : Ranked u) (hk : 0.287*deg F ≤ u.card)
    {R : ℝ} (hR : Real.exp (464/1000 * Module.finrank ℚ F) ≤ budget F R)
    (hn : ¬ManyFull (rank F + u.card + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 1/16 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16)
    (hσ : σ < 6251/100000) (hg : 201927/100000 < log (Gamma (2*σ)))
    (q : Prices σ) (f : Shift σ) :
    common F * (scaled F σ * euler (marked u) σ) ≤
      128 * budget F R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  have hs0 : 0 < σ := by linarith
  have hp := mul_pos (scaled_pos F hs0) (euler_pos (marked u) hs0)
  have hb := shift_paid p hs hσ hg hLayer.degree q (shift_total p hs0 f hu hk)
  have hc := mul_le_mul_of_nonneg_right (below_cost p q hLayer.degree hs0 hσ) hp.le
  have hv := mul_le_mul_of_nonneg_right (above_cost p q hLayer.degree hs0 hσ) hp.le
  have hw := mul_le_mul_of_nonneg_right (square_correction F q) hp.le
  have hm := infinite_estimate (marked u) p hLayer w (marked_inj u) hR
    (by simpa only [Fintype.card_coe] using hn) hs0 ht hst
  have hl := mul_le_mul_of_nonneg_right (main_correction p q) hp.le
  linarith only [hb,hc,hv,hw,hm,hl]

end PositiveUnits.Uniform
