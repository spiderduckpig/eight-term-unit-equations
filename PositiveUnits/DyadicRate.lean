module

public import PositiveUnits.DyadicSelect
public import PositiveUnits.PhysicalRate

/-!
# The Mellin inequality for a prescribed rank

Use the physical and Fourier mixtures at fixed degree d, with
R = exp(l d). The size of the chosen set of prime ideals is fixed
in advance. Only a lower bound a on its density is needed here.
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

namespace PositiveUnits.Dyadic

open Moment
open Physical (Prices budget boost correction_shift)

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

open Independent

variable {F : Type} [Field F] [NumberField F]

private theorem budget_lb (F : Type) [Field F] [NumberField F] {l : ℝ} (hl : 0.0331 ≤ l) :
    exp (314/1000 * Module.finrank ℚ F) ≤ budget F (exp (l * deg F)) := by
  rw [budget,boost,← exp_add]
  apply exp_le_exp.mpr
  change 314/1000 * deg F ≤ l * deg F + 0.28102 * deg F
  linarith only [deg_pos F,mul_le_mul_of_nonneg_right hl (deg_pos F).le]

theorem estimate {S : Type} [Fintype S] (P : S → Place F) (hp : Function.Injective P)
    (p : Profile F) (w : RealPlace F) {σ l : ℝ} (hs : 1/16 < σ) (hσ : σ < 6251/100000)
    (hg : 201927/100000 < log (Gamma (2*σ))) (hd : 10000000 ≤ deg F)
    (q : Prices σ) (hl : 0.0331 ≤ l)
    (hn : ¬ManyFull (rank F + Fintype.card S + 1) (exp (l * deg F)^8)) :
    log (factor F σ) + log (euler P σ) + (σ * (7*log 2) - 0.28102) * deg F ≤
      16 + l * deg F + log (factor F (σ+7/16)) +
        log (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
  have hs0 : 0 < σ := by linarith
  have ht : 1 < 2 * (σ + 7/16) := by linarith
  have he := Physical.euler_bound P p (bounds_of_profile p hd)
    w hp (budget_lb F hl) hn hs0 ht rfl q (correction_shift p hs hσ hg hd q) hσ
  have ha := scaled_pos F hs0
  have hb := factor_pos F (show 0 < σ + 7/16 by linarith)
  have heul := euler_pos P hs0
  have hr0 : 0 < budget F (exp (l * deg F)) := mul_pos (exp_pos _) (Physical.boost_pos _)
  have hζ : 0 < (dedekindZeta F ((2*(σ+7/16) : ℝ) : ℂ)).re := by
    by_contra! hbad
    exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hb.le hbad)))) (mul_pos ha heul)
  have hlog := Real.log_le_log (mul_pos ha heul) he
  have heq : log (budget F (exp (l * deg F))) = l * deg F + 0.28102 * deg F := by
    rw [budget,boost,log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    rfl
  rw [log_mul ha.ne' heul.ne',log_mul (by positivity) (mul_pos hb hζ).ne',
    log_mul (by norm_num) hr0.ne',log_mul hb.ne' hζ.ne',log_scaled F hs0,
    heq,show (128:ℝ) = 2^7 by norm_num,log_pow] at hlog
  rw [show ((7:ℕ) : ℝ) = 7 by norm_num] at hlog
  linarith only [hlog,Witness.Bounds.log_two_bounds.2]

/-- The target exponent per degree that the arithmetic alone can pay for. -/
def rate (a : ℝ) :=
  PositiveUnits.price * (50000001 / 100000000 + baseDensity) + 3044321/10^9 + 6/10^6 +
    7/16 * 0.69314718 - 0.28102 - (0.4748/4 + 5*0.694/32768) -
    1/16/24 - 1/32/80 - 0.3811/310 + (a - 3/32) * base

structure Input (σ : ℝ) : Prop where
  lo : 1/16 < σ
  hi : σ < 6251/100000
  real : 0 < realGain σ
  complex : 0 < complexGain σ
  margin_lb : 1/50000 < margin σ
  gamma : 201927/100000 < log (Gamma (2*σ))
  fees : Fees σ
  prices : Prices σ

private theorem gain_lb {σ a l : ℝ} (u : Input σ) (hu : l ≤ rate a) :
    l + 1/50000 < 49999999/100000000 * complexGain σ - 7/16 * Witness.logRD +
      gainRate σ a + (σ * (7*log 2) - 0.28102) := by
  have hm := u.margin_lb
  have h := mul_le_mul_of_nonneg_right u.lo.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold rate at hu
  unfold margin at hm
  unfold gainRate
  linarith only [hu,hm,h,Witness.Bounds.log_two_bounds.1]

theorem count (p : Profile F) {σ l a : ℝ} (u : Input σ) (hd : 10000000 ≤ deg F)
    (hz : Budget F (2*(σ+7/16))) (ha : 0.30799 ≤ a) (hl : 0.0331 ≤ l) (hr : l ≤ rate a)
    (k : ℕ) (hk : a * deg F ≤ k) (hu : (k:ℝ) ≤ 11/32 * deg F) :
    ManyFull (rank F + k + 1) (exp (l * deg F)^8) := by
  have hs0 : 0 < σ := by linarith only [u.lo]
  have ht : 1 < 2 * (σ + 7/16) := by linarith only [u.lo]
  obtain ⟨v,P,hk',hp,hm⟩ := select p u.fees hs0 ht.le hz ha k hk hu
  rw [← hk']
  by_contra hn
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp p.realPlace
  have he := estimate P hp p w u.lo u.hi u.gamma hd u.prices hl hn
  have hx := mul_lt_mul_of_pos_right (gain_lb u hr) (deg_pos F)
  linarith only [he,hm,hx,log_ratio F hs0,hd,
    mul_le_mul_of_nonneg_right p.complex u.complex.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nrRealPlaces F)) u.real.le,
    mul_le_mul_of_nonneg_left p.disc (deg_pos F).le]

end PositiveUnits.Dyadic
