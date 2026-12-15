module

public import PositiveUnits.PhysicalBlend
public import PositiveUnits.UniformDual
public import Mathlib.Tactic.FinCases

/-!
# The three-scale input and the inverse transform

The input is a subprobability mixture. The slowest exponent gives
a pointwise cutoff, and its square enters the upper estimate.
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
open Physical (Blend radial radial_nn radial_sum)

variable {F : Type} [Field F] [NumberField F]

theorem num_pos (i : Fin 3) : 0 < Cert.num i := by
  fin_cases i <;> decide

theorem width_pos (i : Fin 3) : 0 < Cert.width i := by
  fin_cases i <;> decide

def H : Blend (Fin 3) where
  p _ i := (Cert.num i:ℝ) / Cert.den
  z b i := if b then 1/256 else 1/(Cert.width i:ℝ)
  hp _ i := div_pos (Nat.cast_pos.mpr (num_pos i)) Cert.den_pos
  hz b i := by
    have := width_pos i
    split <;> positivity

def K : Blend (Digit 15) where
  p := prob
  z b j := 1/rate b j
  hp := prob_pos
  hz b j := one_div_pos.mpr (rate_pos b j)

def HK := H.times K
def HH := H.times H

theorem totalH (b : Bool) : ∑ i, H.p b i = 998768/1000000 := by
  norm_num [H,Fin.sum_univ_succ,Cert.num,Cert.den]

theorem local_le (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    H.eval b t ≤ exp (-(1/17212)*t) := by
  have hz (i : Fin 3) : 1/17212 ≤ H.z b i := by
    cases b <;> fin_cases i <;> norm_num [H,Cert.width]
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hz i)) ht))
    (H.hp _ _).le).trans ?_
  rw [← Finset.sum_mul,totalH]
  exact mul_le_of_le_one_left (exp_pos _).le (by norm_num)

theorem h_le {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F)) :
    H.value c x ≤ exp (-(4096/17212)*energy (fun i => c i/16/2) x) := by
  refine (Finset.prod_le_prod₀ (s := univ)
    (fun v _ => show 0 ≤ H.eval (one v) (radial c x v) from
      sum_nonneg fun i _ => mul_nonneg (H.hp _ _).le (exp_pos _).le)
    (fun v _ => local_le (one v) (radial_nn hc x v))).trans_eq ?_
  rw [← exp_sum,radial_sum c x (fun _ => -(1/17212))]
  apply congrArg Real.exp
  unfold energy
  rw [mul_left_comm (-(4096/17212:ℝ)) π]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem h_le_one {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F)) :
    H.value c x ≤ 1 := by
  refine (h_le hc x).trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (mul_nonneg pi_pos.le (sum_nonneg fun i _ => ?_))))
  have := hc i
  positivity

def gate (d : ℕ) := exp (-(14/100)*d)
def delta (d : ℕ) := exp (-(66/1000)*d)

theorem gate_pos (d : ℕ) : 0 < gate d := exp_pos _
theorem delta_pos (d : ℕ) : 0 < delta d := exp_pos _

theorem eligible {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F))
    {d : ℕ} (hx : gate d ≤ H.value c x) :
    exp (-(d:ℝ)) ≤ gauss (fun i => c i/16/2) x := by
  have hh := exp_le_exp.mp (hx.trans (h_le hc x))
  apply exp_le_exp.mpr
  linarith only [hh,Nat.cast_nonneg (α := ℝ) d]

end PositiveUnits.Uniform
