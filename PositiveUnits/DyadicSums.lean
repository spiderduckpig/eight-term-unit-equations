module

public import PositiveUnits.DyadicBudget
public import PositiveUnits.DyadicBest

/-!
# Comparing threshold sums over primes and over norms

Use the three prescribed norms up to 2401 to supply enough primes.
Only the first two are needed in the surplus estimate.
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
variable (F : Type) [Field F] [NumberField F]

def sumAt (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ window cutoff, normalizedPrimeNormCount F (n+2) * g (n+2)

theorem sum_blocks (g : ℕ → ℝ) :
    (∑ u : Blocks F cutoff, g (u.1.val+2)) = sumAt F g * deg F := by
  rw [sumAt,Fintype.sum_sigma,← Finset.sum_attach (window cutoff),Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  change (primeNormCount F (n.val+2) : ℝ) * g (n.val+2) = _
  rw [count_mul]
  ring

theorem excess_eq (σ s t : ℝ) :
    sumAt F (surplus σ s t) = sumAt F (fun q => max (gain σ q - t) 0) -
      windowCost F cutoff s + charge F / 310 + charge F / 2 * (t - base) := by
  unfold sumAt windowCost charge
  rw [Finset.sum_div,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold surplus
  push_cast
  ring

variable {F} (p : Profile F)
include p

theorem enough : 11/32 * deg F ≤ (Fintype.card (Blocks F cutoff) : ℝ) := by
  have he := sum_blocks F (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (deg_pos F).le
  have hsub : ({79,23,2399} : Finset ℕ) ⊆ window cutoff := by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rw [mem_window]
    change n+2 < 2402
    omega
  unfold sumAt
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have h3 : 1/32 ≤ normalizedPrimeNormCount F 81 := p.lower 0
    have h5 : 1/16 ≤ normalizedPrimeNormCount F 25 := p.lower 1
    have h7 : 1/4 ≤ normalizedPrimeNormCount F 2401 := p.lower 2
    norm_num [Finset.sum_insert]
    linarith only [h3,h5,h7]
  · intro n _ _
    simpa only [mul_one] using (normalizedPrimeNormCount_mem F (q:=n+2) (by omega)).1

theorem excess_ge {σ s t : ℝ} (f : Fees σ) (hσ : 0 < σ) (hs : 1 ≤ s) (ht : base ≤ t) :
    (gain σ 25 - t - 1/24)/16 + (gain σ 81 - t - 1/80)/32 ≤
      sumAt F (surplus σ s t) := by
  have hsub : ({79,23} : Finset ℕ) ⊆ window cutoff := by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rw [mem_window]
    change n+2 < 2402
    omega
  unfold sumAt
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have h3 : 1/32 ≤ normalizedPrimeNormCount F 81 := p.lower 0
    have h5 : 1/16 ≤ normalizedPrimeNormCount F 25 := p.lower 1
    have e3 := mul_le_mul_of_nonneg_right h3
      (surplus_nn (t:=t) f hσ (by decide : 1 < 81) (by decide) hs)
    have e5 := mul_le_mul_of_nonneg_right h5
      (surplus_nn (t:=t) f hσ (by decide : 1 < 25) (by decide) hs)
    have h₁ := surplus_ge (σ:=σ) (by decide : 1 < 81) hs ht
    have h₂ := surplus_ge (σ:=σ) (by decide : 1 < 25) hs ht
    norm_num [Finset.sum_insert] at h₁ h₂ ⊢
    linarith only [h₁,h₂,e3,e5]
  · intro n hn _
    exact mul_nonneg (normalizedPrimeNormCount_mem F (q:=n+2) (by omega)).1
      (surplus_nn f hσ (by omega) (mem_window.mp hn) hs)

end PositiveUnits.Dyadic
