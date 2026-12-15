module

public import PositiveUnits.UniformBudget
public import PositiveUnits.UniformContract

/-!
# Reserve the four known norm rows with an arbitrary nonnegative surplus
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

open DedekindResidue

def table (g : ℕ → ℝ) :=
  g 81 / 32 + g 25 / 16 + g 2401 / 4 + 5 * g 256 / 32768

abbrev pool (F : Type) [Field F] [NumberField F] := Blocks F basicCut

variable (F : Type) [Field F] [NumberField F]

def sumAt (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ window basicCut, normalizedPrimeNormCount F (n+2) * g (n+2)

theorem sum_blocks (g : ℕ → ℝ) :
    (∑ u : Blocks F basicCut, g (u.1.val+2)) = sumAt F g * deg F := by
  rw [sumAt,Fintype.sum_sigma,← Finset.sum_attach (window basicCut),Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  change (primeNormCount F (n.val+2) : ℝ) * g (n.val+2) = _
  rw [count_mul]
  ring

theorem density_eq : density F = sumAt F (fun _ => 1) := by
  apply mul_right_cancel₀ (deg_pos F).ne'
  rw [density_mul,← sum_blocks]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem reserve (p : Profile F) (g : ℕ → ℝ)
    (h : ∀ q : ℕ, 1 < q → q < basicCut.bound → 0 ≤ g q) :
    table g ≤ sumAt F g := by
  have hsub : ({79,23,2399,254} : Finset ℕ) ⊆ window basicCut := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    have := basicCut.large
    rw [mem_window]
    omega
  unfold sumAt
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have e3 := mul_le_mul_of_nonneg_right
      (show 1/32 ≤ normalizedPrimeNormCount F 81 from p.lower 0) (h 81 (by decide) (by decide))
    have e5 := mul_le_mul_of_nonneg_right
      (show 1/16 ≤ normalizedPrimeNormCount F 25 from p.lower 1) (h 25 (by decide) (by decide))
    have e7 := mul_le_mul_of_nonneg_right
      (show 1/4 ≤ normalizedPrimeNormCount F 2401 from p.lower 2) (h 2401 (by decide) (by decide))
    have e2 := mul_le_mul_of_nonneg_right
      (show 5/32768 ≤ normalizedPrimeNormCount F 256 from p.lower 3) (h 256 (by decide) (by decide))
    norm_num [Finset.sum_insert,table]
    linarith only [e3,e5,e7,e2]
  · intro n hn _
    exact mul_nonneg (normalizedPrimeNormCount_mem F (q:=n+2) (by omega)).1
      (h _ (by omega) (mem_window.mp hn))

theorem density_lb (p : Profile F) : baseDensity ≤ density F := by
  rw [density_eq]
  convert reserve F p (fun _ => 1) (fun _ _ _ => zero_le_one) using 1
  norm_num [baseDensity,table]

def below (u : Finset (pool F)) (m : ℕ) := u.filter (fun a => a.1.val+2 ≤ m)

theorem below_eq (u : Finset (pool F)) (m : ℕ) :
    ((below F u m).card:ℝ) = ∑ a ∈ u, if a.1.val+2 ≤ m then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [below]

theorem below_lb (p : Profile F) (m : ℕ) :
    table (fun q => if q ≤ m then 1 else 0) * deg F ≤ ((below F univ m).card:ℝ) := by
  rw [below_eq,sum_blocks F (fun q => if q ≤ m then 1 else 0)]
  refine mul_le_mul_of_nonneg_right (reserve F p _ ?_) (deg_pos F).le
  intro q _ _
  split <;> norm_num

theorem below81 (p : Profile F) :
    3/32 * deg F ≤ ((below F univ 81).card:ℝ) := by
  have h := below_lb F p 81
  rw [show table (fun q => if q ≤ 81 then 1 else 0) = 3/32 by norm_num [table]] at h
  exact h

theorem below2401 (p : Profile F) :
    11/32 * deg F ≤ ((below F univ 2401).card:ℝ) := by
  have h := below_lb F p 2401
  rw [show table (fun q => if q ≤ 2401 then 1 else 0) = baseDensity by norm_num [table,baseDensity]] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num [baseDensity]) (deg_pos F).le) h

end PositiveUnits.Uniform
