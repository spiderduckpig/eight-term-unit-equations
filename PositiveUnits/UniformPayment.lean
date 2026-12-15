module

public import PositiveUnits.UniformCharge

/-!
# Two budgets for selecting the smallest k primes
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Uniform

open PositiveUnits.Dyadic (Fees)

variable {F : Type} [Field F] [NumberField F] {σ s t a b : ℝ}

def net (σ : ℝ) := primeGain σ - 3044321/10^9 - 6/10^6

theorem weighted_const (F : Type) [Field F] [NumberField F] (g : ℕ → ℝ) (z : ℝ) :
    sumAt F (fun q => g q - z) = sumAt F g - density F * z := by
  rw [density_eq]
  unfold sumAt
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_mul]

private theorem broad_sum (p : Profile F) (f : Fees σ)
    (hσ : 0 < σ) (hσ' : σ < 6251/100000) (ha : Affordable basicCut 0.1 σ)
    (hs : 1 < s) (ht : 0 ≤ t) (hb : baseDensity ≤ b) (hbd : b ≤ density F) :
    primeGain σ - 3044321/10^9 + (b-baseDensity)*0.1 - b*t ≤
      sumAt F (largeSurplus σ s t) := by
  let z := max (0.1 - t) 0
  have hz (q) (hq : 1 < q) (hw : q < basicCut.bound) : z ≤ largeSurplus σ s t q := by
    refine max_le ?_ (large_nn f hσ hσ' ha hq hw hs)
    exact (sub_le_sub (earn hσ hσ' ha hq hw hs) le_rfl).trans (large_net ht hq)
  have he := reserve F p (fun q => largeSurplus σ s t q - z)
    (fun q hq hw => sub_nonneg.mpr (hz q hq hw))
  rw [weighted_const] at he
  have hi : (b-baseDensity)*(0.1-t) ≤ (density F-baseDensity)*z :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hb)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub hbd le_rfl) (le_max_right _ _))
  unfold table at he
  unfold baseDensity at hi ⊢
  unfold primeGain
  linarith only [hi,he,Analytic.small_euler hs.le,
    large_net (s:=s) (σ:=σ) ht (q:=81) (by decide),
    large_net (s:=s) (σ:=σ) ht (q:=25) (by decide),
    large_net (s:=s) (σ:=σ) ht (q:=2401) (by decide),
    large_net (s:=s) (σ:=σ) ht (q:=256) (by decide)]

theorem broad_payment (p : Profile F) (f : Fees σ)
    (hσ : 0 < σ) (hσ' : σ < 6251/100000) (ha : Affordable basicCut 0.1 σ)
    (hs : 1 < s) (hf : Budget F s) (ht : 0 ≤ t)
    (hb : baseDensity ≤ b) (hbd : b ≤ density F) (hk : t = 0 ∨ b + 0.3811/2 ≤ a) :
    net σ + (b-baseDensity)*0.1 ≤ a*t + sumAt F (excess σ t) -
      log (dedekindZeta F (s:ℂ)).re / deg F := by
  have he := broad_sum p f hσ hσ' ha hs ht hb hbd
  have hx : sumAt F (largeSurplus σ s t) =
      sumAt F (excess σ t) - windowCost F basicCut s + charge F / 2 * t := by
    unfold sumAt windowCost charge
    rw [Finset.sum_div,Finset.sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold largeSurplus
    push_cast
    ring
  have hi : 0 ≤ (a-b-charge F/2)*t := by
    rcases hk with h|h
    · rw [h,mul_zero]
    · exact mul_nonneg (by linarith only [h,hf.window]) ht
  unfold net
  linarith only [he,hx,hi,hf.tail]

def lossRate (a : ℝ) := 0.4748*(baseDensity-a) + 0.0005*(0.365-baseDensity)

theorem narrow_payment (p : Profile F) (f : Fees σ) (hσ : 0 < σ)
    (hs : 1 < s) (hf : Budget F s) (hd : density F ≤ 0.365)
    (ha : 0.287 ≤ a) (ha' : a ≤ baseDensity) :
    net σ - lossRate a ≤ a*t + sumAt F (excess σ t) -
      log (dedekindZeta F (s:ℂ)).re / deg F := by
  have he := reserve F p (smallSurplus σ s t)
    (fun _ hq _ => small_nn f hσ hq hs)
  have hx : sumAt F (smallSurplus σ s t) = sumAt F (excess σ t) -
      windowCost F basicCut s + density F * (0.0005+extra t) := by
    rw [density_eq]
    unfold sumAt windowCost
    rw [Finset.sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold smallSurplus
    ring
  have hp : 0 ≤ extra t := le_max_right _ _
  have h₁ : t-0.4748 ≤ extra t := le_max_left _ _
  have hi := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha')
  have hj := mul_nonneg (show 0 ≤ a+1/4-density F by linarith only [ha,hd]) hp
  unfold table at he
  unfold net lossRate primeGain
  unfold baseDensity at hi ⊢
  linarith only [he,hx,hi,hj,hd,Analytic.small_euler hs.le,hf.tail,
    small_net σ s t 81,small_net σ s t 25,small_seven (s:=s) (t:=t) f,small_net σ s t 256]

end PositiveUnits.Uniform
