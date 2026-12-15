module

public import PositiveUnits.MixMass

/-!
# Expansion into ordinary Fourier tests

A single function V on the dual space supplies both integrands. Multiplying
the original upper Gaussian by V^n gives the mixture of the local masses
of order n. The binomial identity applies to every integer n.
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

namespace PositiveUnits.Mix

open Moment
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def slice (c : index F → ℝ) (ξ : Vec (index F)) (v : InfinitePlace F) :=
  π * ∑ i : index F, if whereAt i = v then ((1/128)/c i) * ξ i ^ 2 else 0

private theorem regroup (c : index F → ℝ) (ξ : Vec (index F))
    (a : InfinitePlace F → ℝ) :
    ∑ v, a v * slice c ξ v =
      energy (fun i => a (whereAt i) * ((1/128)/c i)) ξ := by
  simp only [slice,energy,mul_left_comm (a _) π, ← Finset.mul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext v
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite,mul_assoc]

def part (b : Bool) (t : ℝ) :=
  exp (-frequency b*t) * (1 + 2/5 * exp (-spacing b*t))

def V (c : index F → ℝ) (ξ : Vec (index F)) :=
  ∏ v, part (one v) (slice c ξ v)

def mixTest (c : index F → ℝ) (n : ℕ) (ξ : Vec (index F)) :=
  test c (1/128) ξ * V c ξ ^ n

theorem V_pos (c : index F → ℝ) (ξ : Vec (index F)) : 0 < V c ξ :=
  Finset.prod_pos fun _ _ => by unfold part; positivity

theorem mix_pos (c : index F → ℝ) (n : ℕ) (ξ : Vec (index F)) :
    0 < mixTest c n ξ := mul_pos (test_pos _ _ _) (pow_pos (V_pos _ _) _)

theorem part_pow (b : Bool) (n : ℕ) (t : ℝ) :
    exp (-t) * part b t^n =
      ∑ j : Digit n, amp j * exp (-(rate b j)*t) := by
  rw [part,mul_pow,← amp_binom,← Real.exp_nat_mul,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul,mul_left_comm _ (amp j),mul_left_comm _ (amp j),
    ← exp_add,← exp_add,rate]
  congr 2
  ring

theorem original_test (c : index F → ℝ) (ξ : Vec (index F)) :
    test c (1/128) ξ = ∏ v, exp (-slice c ξ v) := by
  have he := regroup c ξ (fun _ => 1)
  simp only [one_mul] at he
  rw [test,gauss,← exp_sum,Finset.sum_neg_distrib,he]

theorem picked_test (c : index F → ℝ) (k : Pick F n) (ξ : Vec (index F)) :
    ∏ v, exp (-(scales k v) * slice c ξ v) = test (tuned c k) (1/128) ξ := by
  have he (i : index F) :
      1/128 / tuned c k i = scales k (whereAt i) * (1/128/c i) := by
    rw [tuned,at_place]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  simp only [test,gauss,← exp_sum,neg_mul,Finset.sum_neg_distrib,regroup,he]

theorem expand_test (c : index F → ℝ) (n : ℕ) (ξ : Vec (index F)) :
    mixTest c n ξ = ∑ k : Pick F n, ampAll k * test (tuned c k) (1/128) ξ := by
  rw [mixTest,original_test,V,← Finset.prod_pow,← Finset.prod_mul_distrib]
  simp only [part_pow]
  rw [Fintype.prod_sum (κ := fun _ : InfinitePlace F => Digit n)]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  exact congrArg (fun t => ampAll k * t) (picked_test c k ξ)

theorem mix_integral {c : index F → ℝ} (hc : ∀ i, 0 < c i) (n : ℕ) :
    Integrable (mixTest c n) ∧ (∫ ξ, mixTest c n ξ) = mass c (1/128) * factorM F n := by
  have hh (k : Pick F n) := test_integral (tuned_pos hc k) (by norm_num : (0:ℝ) < 1/128)
  have hi (k : Pick F n) := (hh k).1.const_mul (ampAll k)
  rw [show mixTest c n =
      fun ξ => ∑ k : Pick F n, ampAll k * test (tuned c k) (1/128) ξ from
      funext (expand_test c n)]
  refine ⟨integrable_finsetSum _ fun k _ => hi k,?_⟩
  rw [integral_finsetSum _ fun k _ => hi k,← weight_total,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,(hh k).2,tuned_mass hc k]

end PositiveUnits.Mix
