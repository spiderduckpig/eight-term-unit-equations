module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A centered Gaussian inequality for ordered sums

If the inputs are weighted by a Gaussian, shift each by its weighted mean.
Convolving once with this translated counting measure dominates multiplication
by the original mass. Iteration uses the same shift for every summand.
There is no radius cutoff or concentration error.
-/
@[expose] public section
noncomputable section
open scoped Real BigOperators Classical
open Finset
namespace PositiveUnits

variable {ι α : Type*} [Fintype ι] [Fintype α]

def energy (c x : ι → ℝ) : ℝ := π * ∑ i, c i * x i ^ 2

def gauss (c x : ι → ℝ) : ℝ := Real.exp (-energy c x)

theorem gauss_pos (c x : ι → ℝ) : 0 < gauss c x := Real.exp_pos _

def center (c : ι → ℝ) (x : α → ι → ℝ) : ι → ℝ := fun i =>
  (∑ a, gauss c (x a) * x a i) / ∑ a, gauss c (x a)

private theorem centered_sum (c : ι → ℝ) (x : α → ι → ℝ) (i : ι) :
    ∑ a, gauss c (x a) * (x a i - center c x i) = 0 := by
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    have hp : 0 < ∑ a, gauss c (x a) :=
      sum_pos (fun a _ => gauss_pos _ _) univ_nonempty
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, center]
    rw [mul_div_cancel₀ _ hp.ne', sub_self]

private theorem energy_identity (c y m b : ι → ℝ) :
    -energy c (b + (y - m)) =
      -energy c b + -energy c y +
        (energy c m + ∑ i, (-2 * π * c i * (b i - m i)) * (y i - m i)) := by
  simp only [energy, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_neg_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The linear error in the tangent bound sums to zero. -/
theorem gauss_shift {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (x : α → ι → ℝ) (b : ι → ℝ) :
    gauss c b * (∑ a, gauss c (x a)) ≤
      ∑ a, gauss c (b + (x a - center c x)) := by
  let m := center c x
  let u := fun i => -2 * π * c i * (b i - m i)
  let e := fun a => ∑ i, u i * (x a i - m i)
  have hz : ∑ a, gauss c (x a) * e a = 0 := by
    simp only [e, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm (gauss c (x _)) (u i)]
    rw [← mul_sum, centered_sum, mul_zero]
  have hn : 0 ≤ energy c m := mul_nonneg Real.pi_pos.le
    (sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _))
  calc
    _ = ∑ a, gauss c b * gauss c (x a) * (e a + 1) := by
      simp only [mul_assoc, mul_add, mul_one, ← mul_sum, sum_add_distrib, hz, mul_zero, zero_add]
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      change _ ≤ Real.exp (-energy c (b + (x a - m)))
      rw [energy_identity, Real.exp_add, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (gauss_pos _ _).le (gauss_pos _ _).le)
      exact le_trans (add_le_add_left (le_add_of_nonneg_left hn) 1)
        (Real.add_one_le_exp _)

/-- For every arity, repetitions allowed, with the shift applied before summing. -/
theorem gauss_tuples {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (x : α → ι → ℝ) (k : ℕ) :
    (∑ a, gauss c (x a)) ^ k ≤
      ∑ f : Fin k → α, gauss c (∑ i, (x (f i) - center c x)) := by
  induction k with
  | zero => simp [gauss, energy]
  | succ k ih =>
    rw [pow_succ, ← (Fin.consEquiv (fun _ : Fin (k + 1) => α)).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ih
      (sum_nonneg fun a _ => (gauss_pos _ _).le)) ?_
    rw [sum_mul]
    refine sum_le_sum fun f _ => ?_
    have he (a : α) :
        (∑ i, (x (Fin.consEquiv (fun _ : Fin (k+1) => α) (a, f) i) - center c x)) =
          (∑ i, (x (f i) - center c x)) + (x a - center c x) := by
      rw [Fin.sum_univ_succ, add_comm]
      simp [Fin.consEquiv]
    simp only [he]
    exact gauss_shift hc x _

end PositiveUnits
