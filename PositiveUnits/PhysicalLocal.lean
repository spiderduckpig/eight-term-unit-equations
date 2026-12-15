module

public import PositiveUnits.PhysicalBlend

/-!
# A binomial mixture in the original lattice variables

The selected weight is the square of h. Its third and fourth powers
enter the error and norm estimates. K is the inverse Fourier kernel.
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

variable {F : Type} [Field F] [NumberField F]

def frac : ℝ := 1091/10000
def slow (b : Bool) : ℝ := if b then 1/512 else 1/868
def fast (b : Bool) : ℝ := if b then 1/512 else 1/64

def localH (b : Bool) (t : ℝ) :=
  frac * exp (-fast b*t) + (1-frac) * exp (-slow b*t)

def h (c : index F → ℝ) (x : Vec (index F)) :=
  ∏ v, localH (one v) (radial c x v)

def H (n : ℕ) [NeZero n] : Blend (Digit n) where
  p _ i := (n.choose i.val:ℝ) * frac^i.val * (1-frac)^(n-i.val)
  z b i := n*slow b + i.val*(fast b-slow b)
  hp _ i := by
    have := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
    have : 0 < 1-frac := by norm_num [frac]
    have : 0 < frac := by norm_num [frac]
    positivity
  hz b i := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    refine add_pos_of_pos_of_nonneg (mul_pos hn ?_) (mul_nonneg (Nat.cast_nonneg _) ?_)
    · cases b <;> norm_num [slow]
    · cases b <;> norm_num [slow,fast]

def K : Blend (Digit 15) where
  p := prob
  z b j := 1/rate b j
  hp := prob_pos
  hz b j := one_div_pos.mpr (rate_pos b j)

def HK (n : ℕ) [NeZero n] := (H n).times K

theorem h_pos (c : index F → ℝ) (x : Vec (index F)) : 0 < h c x := by
  have ha : 0 < 1-frac := by norm_num [frac]
  have hb : 0 < frac := by norm_num [frac]
  exact prod_pos fun _ _ => by unfold localH; positivity

theorem localH_pow (b : Bool) (t : ℝ) (n : ℕ) [NeZero n] :
    (H n).eval b t = localH b t ^ n := by
  rw [localH,add_pow,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  change (n.choose i.val:ℝ) * frac^i.val * (1-frac)^(n-i.val) *
    exp (-(n*slow b + i.val*(fast b-slow b))*t) = _
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  rw [show -((n:ℝ)*slow b + i.val*(fast b-slow b))*t =
      i.val*(-fast b*t) + ((n-i.val:ℕ):ℝ)*(-slow b*t) by
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring, exp_add]
  ring

theorem H_value (n : ℕ) [NeZero n] (c : index F → ℝ) (x : Vec (index F)) :
    (H n).value c x = h c x ^ n := by
  simp only [Blend.value,h,localH_pow,Finset.prod_pow]

theorem HK_value (n : ℕ) [NeZero n] (c : index F → ℝ) (x : Vec (index F)) :
    (HK n).value c x = h c x ^ n * K.value c x := by
  rw [HK,Blend.value_times,H_value]

theorem localH_le (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    localH b t ≤ exp (-(1/868)*t) := by
  have hs : 1/868 ≤ slow b := by cases b <;> norm_num [slow]
  have hf : 1/868 ≤ fast b := by cases b <;> norm_num [fast]
  have ha : 0 ≤ 1-frac := by norm_num [frac]
  have hb : 0 ≤ frac := by norm_num [frac]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hf) ht)) hb)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht)) ha)).trans_eq ?_
  ring

theorem h_le {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F)) :
    h c x ≤ exp (-(256/868)*energy (fun i => c i/2) x) := by
  have ha : 0 ≤ 1-frac := by norm_num [frac]
  have hb : 0 ≤ frac := by norm_num [frac]
  refine (Finset.prod_le_prod₀ (s := univ)
    (fun v _ => show 0 ≤ localH (one v) (radial c x v) by unfold localH; positivity)
    (fun v _ => localH_le (one v) (radial_nn hc x v))).trans_eq ?_
  rw [← exp_sum,radial_sum c x (fun _ => -(1/868))]
  apply congrArg Real.exp
  unfold energy
  rw [mul_left_comm (-(256/868:ℝ)) π]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem h_le_one {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F)) :
    h c x ≤ 1 := by
  refine (h_le hc x).trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (mul_nonneg pi_pos.le (sum_nonneg fun i _ => ?_))))
  exact mul_nonneg (div_nonneg (hc i).le (by norm_num)) (sq_nonneg _)

def gate (d : ℕ) := exp (-(227/10000)*d)
def discount (d : ℕ) := exp (-(4468/100000)*d)
def delta (d : ℕ) := exp (-(2198/100000)*d)

theorem gate_pos (d : ℕ) : 0 < gate d := exp_pos _
theorem discount_pos (d : ℕ) : 0 < discount d := exp_pos _
theorem delta_pos (d : ℕ) : 0 < delta d := exp_pos _

theorem eligible {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F))
    {d : ℕ} (hx : gate d ≤ h c x) :
    exp (-(d:ℝ)) ≤ gauss (fun i => c i/2) x := by
  have hh := exp_le_exp.mp (hx.trans (h_le hc x))
  apply exp_le_exp.mpr
  linarith only [hh,Nat.cast_nonneg (α := ℝ) d]

theorem retained {x : ℝ} {d : ℕ} (hx : gate d ≤ x) :
    discount d * x ^ 2 ≤ delta d * x ^ 3 := by
  have he : discount d = delta d * gate d := by
    rw [discount,delta,gate,← exp_add]
    congr 1
    ring
  rw [he,mul_assoc,show x^3 = x*x^2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (sq_nonneg x)) (delta_pos _).le

end PositiveUnits.Physical
