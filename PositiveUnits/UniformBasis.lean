module

public import PositiveUnits.UniformPower
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring

/-!
# The four-frequency test

The type Digit n indexes the four nonnegative multiplicities summing
to n, with the last multiplicity determined by the first three.
Every term of the expansion has strictly positive amplitude.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Finset Real
open scoped Classical
namespace PositiveUnits.Uniform
open Cert

abbrev Digit (n : ℕ) :=
  Σ i : Fin (n+1), Σ j : Fin (n-i.val+1), Fin (n-i.val-j.val+1)

instance (n : ℕ) : Nonempty (Digit n) := ⟨⟨0,0,0⟩⟩

variable {n : ℕ}

def sp (u : Digit n) := speed n u.1 u.2.1 u.2.2
def weight (u : Digit n) := floorMass n u.1 u.2.1 u.2.2
def amp (u : Digit n) := (coeff n u.1 u.2.1 u.2.2 : ℝ) / 2000^n
def rate (b : Bool) (u : Digit n) : ℝ :=
  if b then 1+17*n else (sp u:ℝ)/2

theorem sp_pos (u : Digit n) : 0 < sp u := by
  unfold sp speed
  omega

theorem rate_pos (b : Bool) (u : Digit n) : 0 < rate b u := by
  have := sp_pos u
  cases b <;> simp [rate] <;> positivity

theorem amp_pos (u : Digit n) : 0 < amp u := by
  obtain ⟨i,j,k⟩ := u
  have hh {m l : ℕ} (h : l < m+1) : 0 < binom m l := by
    rw [binom_eq (Nat.le_of_lt_succ h)]
    exact Nat.choose_pos (Nat.le_of_lt_succ h)
  have hi := hh i.isLt
  have hj := hh j.isLt
  have hk := hh k.isLt
  apply div_pos _ (by positivity)
  apply Nat.cast_pos.mpr
  simp only [coeff]
  positivity

theorem sum_digit {α : Type} [AddCommMonoid α] (m : ℕ) (f : Digit m → α) :
    (∑ u, f u) = ∑ i : Fin (m+1), ∑ j : Fin (m-i.val+1),
      ∑ k : Fin (m-i.val-j.val+1), f ⟨i,j,k⟩ := by
  simp only [Digit,Fintype.sum_sigma]

theorem grid_sum (m : ℕ) (f : ℕ → ℕ → ℕ) :
    (grid m f:ℝ) = ∑ u : Digit m, (f (sp u) (weight u):ℝ) := by
  rw [sum_digit]
  simp only [grid,cast_total,sp,weight]

private theorem binom_power (x y : ℝ) (m : ℕ) :
    (x+y)^m = ∑ i : Fin (m+1), x^i.val * y^(m-i.val) * (m.choose i.val:ℝ) := by
  rw [add_pow,← Fin.sum_univ_eq_sum_range]

theorem expand (m : ℕ) (a b c d : ℝ) :
    ((985*a + (402*b + (385*c + 228*d))) / 2000)^m =
      ∑ u : Digit m, amp u * (a^u.1.val * b^u.2.1.val * c^u.2.2.val *
        d^(m-u.1.val-u.2.1.val-u.2.2.val)) := by
  rw [div_pow,binom_power,sum_digit,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [binom_power,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [binom_power,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [amp,coeff,binom_eq (Nat.le_of_lt_succ i.isLt),binom_eq (Nat.le_of_lt_succ j.isLt),
    binom_eq (Nat.le_of_lt_succ k.isLt)]
  push_cast
  simp only [mul_pow]
  ring

theorem amp_sum (m : ℕ) : ∑ u : Digit m, amp u = 1 := by
  have he := expand m 1 1 1 1
  norm_num at he
  exact he.symm

def part (b : Bool) (t : ℝ) : ℝ :=
  if b then exp (-17*t) else
    (985*exp (-(3/2)*t) + (402*exp (-105*t) +
      (385*exp (-1141*t) + 228*exp (-8127*t)))) / 2000

theorem part_pos (b : Bool) (t : ℝ) : 0 < part b t := by
  cases b <;> simp [part] <;> positivity

theorem part_pow (b : Bool) (m : ℕ) (t : ℝ) :
    exp (-t) * part b t^m =
      ∑ u : Digit m, amp u * exp (-(rate b u)*t) := by
  cases b
  · simp only [part,Bool.false_eq_true,ite_false]
    rw [expand,Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_left_comm,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
      ← Real.exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 2
    simp only [rate,Bool.false_eq_true,ite_false,sp,speed]
    push_cast
    ring
  · simp only [part,rate,ite_true,← Finset.sum_mul,amp_sum,one_mul]
    rw [← Real.exp_nat_mul,← exp_add]
    congr 1
    ring

end PositiveUnits.Uniform
