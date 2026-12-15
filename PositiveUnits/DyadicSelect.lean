module

public import PositiveUnits.DyadicSums

/-!
# Mark a prescribed number of prime ideals

At the threshold t the coefficient of (t - base) is nonnegative.
This is the reason the argument works with uncontrolled splitting
at the other rational primes in the window.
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

namespace PositiveUnits.Dyadic

open DedekindResidue
variable {F : Type} [Field F] [NumberField F]

def gainRate (σ a : ℝ) :=
  primeGain σ - (0.4748/4 + 5*0.694/32768) - 1/16/24 - 1/32/80 - 0.3811/310 +
    (a - 3/32) * base

theorem normalized (p : Profile F) {σ s t a : ℝ} (f : Fees σ) (hσ : 0 < σ)
    (hs : 1 ≤ s) (hz : Budget F s) (ht : base ≤ t) (ha : 0.30799 ≤ a) :
    gainRate σ a ≤ a*t + sumAt F (fun q => max (gain σ q - t) 0) -
      log (dedekindZeta F (s:ℂ)).re / deg F := by
  have he := excess_ge p f hσ hs ht
  rw [excess_eq] at he
  have h : 0 ≤ (a - 3/32 - charge F/2) * (t - base) :=
    mul_nonneg (by linarith only [hz.window,ha]) (sub_nonneg.mpr ht)
  unfold gainRate primeGain
  linarith only [he,h,hz.combined,f.two,f.seven]

theorem top_gain (p : Profile F) {σ s a : ℝ} (f : Fees σ) (hσ : 0 < σ)
    (hs : 1 ≤ s) (hz : Budget F s) (ha : 0.30799 ≤ a)
    (k : ℕ) (hk : a * deg F ≤ k) (hu : (k:ℝ) ≤ 11/32 * deg F) :
    ∃ u : Finset (Blocks F cutoff), u.card = k ∧
      gainRate σ a * deg F ≤ (∑ i ∈ u, gain σ (i.1.val+2)) -
        log (dedekindZeta F (s:ℂ)).re := by
  have hk' : k ≤ Fintype.card (Blocks F cutoff) := by exact_mod_cast hu.trans (enough p)
  have hp : 0 < k := (Nat.cast_pos (α:=ℝ)).mp
    ((mul_pos (by linarith : 0 < a) (deg_pos F)).trans_le hk)
  let g := fun i : Blocks F cutoff => gain σ (i.1.val+2)
  have hb (i : Blocks F cutoff) : base ≤ g i :=
    min_gain f hσ (by omega) (mem_window.mp i.1.property)
  obtain ⟨u,t,hcard,ht,he⟩ := threshold g hb k hp hk'
  refine ⟨u,hcard,?_⟩
  have hx := mul_le_mul_of_nonneg_right (normalized p f hσ hs hz ht ha) (deg_pos F).le
  rw [sub_mul,div_mul_cancel₀ _ (deg_pos F).ne'] at hx
  unfold g at he
  rw [he,sum_blocks F (fun q => max (gain σ q - t) 0)]
  linarith only [hx,mul_le_mul_of_nonneg_right hk (show 0 ≤ t by unfold base at ht; linarith)]

theorem select (p : Profile F) {σ s a : ℝ} (f : Fees σ) (hσ : 0 < σ)
    (hs : 1 ≤ s) (hz : Budget F s) (ha : 0.30799 ≤ a)
    (k : ℕ) (hk : a * deg F ≤ k) (hu : (k:ℝ) ≤ 11/32 * deg F) :
    ∃ (u : Finset (Blocks F cutoff)) (P : ↥u → Place F), Fintype.card ↥u = k ∧
      Function.Injective P ∧
      gainRate σ a * deg F ≤ log (euler P σ) - log (dedekindZeta F (s:ℂ)).re := by
  obtain ⟨u,hc,hl⟩ := top_gain p f hσ hs hz ha k hk hu
  let P := fun i : ↥u => marks F cutoff i.val
  refine ⟨u,P,by rw [Fintype.card_coe,hc],(marks_inj F cutoff).comp Subtype.val_injective,?_⟩
  rw [log_euler P hσ]
  rw [← Finset.sum_attach u] at hl
  have he (i : ↥u) : Ideal.absNorm (P i).asIdeal = i.val.1.val+2 := i.val.2.property
  simpa only [he,Finset.attach_eq_univ] using hl

end PositiveUnits.Dyadic
