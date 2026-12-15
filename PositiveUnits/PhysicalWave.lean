module

public import PositiveUnits.PhysicalDual
public import PositiveUnits.MixYoung

/-!
# The two powers of the dual test and their integrals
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

namespace PositiveUnits.Physical

open Moment
open Mix (Digit Pick one whereAt at_place sum_by_place)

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
  exp (-frequency b*t) * (1 + 643/2000 * exp (-spacing b*t))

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

private theorem young (x y : ℝ) :
    16*y^15*x ≤ x^16 + 15*y^16 := by
  have e : x^16 + 15*y^16 - 16*y^15*x =
      (x^8-y^8)^2 + 2*(y^4*(x^4-y^4))^2 +
      4*(y^6*(x^2-y^2))^2 + 8*(y^7*(x-y))^2 := by ring
  rw [← sub_nonneg,e]
  positivity

theorem moment_lower {c : index F → ℝ} (hc : ∀ i, 0 < c i)
    (f g : Vec (index F) → ℝ) (hfg : ∀ ξ, (max (f ξ) 0)^16 ≤ g ξ)
    (hi : Integrable fun ξ => mixTest c 15 ξ * f ξ)
    (hj : Integrable fun ξ => test c (1/128) ξ * g ξ)
    (hp : 0 ≤ ∫ ξ, mixTest c 15 ξ * f ξ) :
    (∫ ξ, mixTest c 15 ξ * f ξ)^16 ≤
      (∫ ξ, test c (1/128) ξ * g ξ) * (mass c (1/128) * factorM F 16)^15 := by
  let z := ∫ ξ, mixTest c 15 ξ * f ξ
  let M := mass c (1/128) * factorM F 16
  let a := z / M
  have hm : 0 < M := mul_pos (mass_pos hc (by norm_num)) (factorM_pos _ _)
  have ha : 0 ≤ a := div_nonneg hp hm.le
  obtain ⟨hk,he⟩ := mix_integral hc 16
  have hr (ξ) : 16*a^15 * (mixTest c 15 ξ * f ξ) ≤
      test c (1/128) ξ * g ξ + 15*a^16 * mixTest c 16 ξ := by
    have h := young (max (f ξ) 0) (a * V c ξ)
    have hv := V_pos c ξ
    have hp' := test_pos c (1/128) ξ
    have hh := mul_le_mul_of_nonneg_left (le_max_left (f ξ) 0)
      (by positivity : 0 ≤ 16 * (a*V c ξ)^15)
    have hu := mul_le_mul_of_nonneg_left
      (hh.trans (h.trans (add_le_add (hfg ξ) le_rfl))) hp'.le
    unfold mixTest
    linarith only [hu]
  have h := integral_mono (hi.const_mul (16*a^15)) (hj.add (hk.const_mul (15*a^16))) hr
  simp only [Pi.add_apply] at h
  rw [integral_add hj (hk.const_mul (15*a^16)), integral_const_mul,integral_const_mul,he] at h
  have hza : z = a*M := (div_mul_cancel₀ _ hm.ne').symm
  change 16*a^15*z ≤ _ + 15*a^16*M at h
  change z^16 ≤ _ * M^15
  rw [hza] at h ⊢
  have h' : a^16*M ≤ (∫ ξ, test c (1/128) ξ * g ξ) := by linarith only [h]
  exact (show (a*M)^16 = a^16*M*M^15 by ring).trans_le
    (mul_le_mul_of_nonneg_right h' (pow_nonneg hm.le _))

end PositiveUnits.Physical
