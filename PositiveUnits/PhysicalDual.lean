module

public import PositiveUnits.MixMass

/-!
# Dual parameters for an input weight which is itself a mixture

The complex frequencies are 27/10 and 1477/10. At a real place
they coincide. The proof uses the same Young inequality as before.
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

def amp {n : ℕ} (j : Digit n) : ℝ := (n.choose j.val : ℝ) * (643/2000:ℝ)^j.val

def frequency (b : Bool) : ℝ := if b then 17 else 27/10
def spacing (b : Bool) : ℝ := if b then 0 else 145

def rate {n : ℕ} (b : Bool) (j : Digit n) :=
  1 + frequency b * n + spacing b * j.val

theorem rate_pos {n : ℕ} (b : Bool) (j : Digit n) : 0 < rate b j := by
  cases b <;> simp [rate,frequency,spacing] <;> positivity

theorem amp_pos {n : ℕ} (j : Digit n) : 0 < amp j := by
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))) (by positivity)

def localWeight {n : ℕ} (b : Bool) (j : Digit n) :=
  amp j / (if b then √(rate b j) else rate b j)

def localMass (n : ℕ) (b : Bool) := ∑ j : Digit n, localWeight b j

theorem localWeight_pos {n : ℕ} (b : Bool) (j : Digit n) : 0 < localWeight b j := by
  have := rate_pos b j
  exact div_pos (amp_pos j) (by split <;> positivity)

theorem localMass_pos (n : ℕ) (b : Bool) : 0 < localMass n b :=
  Finset.sum_pos (fun j _ => localWeight_pos _ j) univ_nonempty

def prob (b : Bool) (j : Digit 15) := localWeight b j / localMass 15 b

theorem prob_pos (b : Bool) (j : Digit 15) : 0 < prob b j :=
  div_pos (localWeight_pos _ _) (localMass_pos _ _)

theorem prob_sum (b : Bool) : ∑ j : Digit 15, prob b j = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (localMass_pos _ _).ne'

theorem amp_binom (n : ℕ) (x : ℝ) :
    ∑ j : Digit n, amp j * x^j.val = (1 + 643/2000*x)^n := by
  rw [add_comm (1:ℝ),add_pow,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,mul_pow]
  unfold amp
  ring

theorem real_mass (n : ℕ) : localMass n true = (1+643/2000:ℝ)^n / √(1+17*n) := by
  have h := amp_binom n 1
  simp only [one_pow,mul_one] at h
  simp only [localMass,localWeight,rate,spacing,frequency,ite_true,zero_mul,add_zero,
    ← Finset.sum_div,h]

theorem mass_high :
    localMass 16 true ^ 15 ≤ exp (8*1) * localMass 15 true ^ 16 := by
  rw [real_mass,real_mass]
  have h : 16 ≤ √(1+17*(16:ℝ)) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hh : 16 ≤ exp (8*1) := by
    have := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8) 3
    norm_num [sum_range_succ,Nat.factorial] at this
    rw [mul_one]
    linarith
  simp only [Nat.cast_ofNat]
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (1+643/2000:ℝ)^16) (by norm_num : (0:ℝ) < 16) h) 15).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [show 1+17*(15:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

set_option maxHeartbeats 18000000 in
theorem mass_low :
    localMass 16 false ^ 15 ≤ exp (8*(2*0.281)) * localMass 15 false ^ 16 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8*(2*0.281)) 23) (by positivity))
  norm_num [localMass,localWeight,amp,rate,frequency,spacing,Digit,Fin.sum_univ_succ,
    Nat.choose,Finset.sum_range_succ,Nat.factorial]

def price (b : Bool) : ℝ := if b then 1 else 2*0.281

theorem mass_ineq (b : Bool) :
    localMass 16 b ^ 15 ≤ exp (8*price b) * localMass 15 b ^ 16 := by
  cases b
  · exact mass_low
  · exact mass_high

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def factorM (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  ∏ v : InfinitePlace F, localMass n (one v)

def ampAll (k : Pick F n) := ∏ v, amp (k v)
def weightAll (k : Pick F n) := ∏ v, localWeight (one v) (k v)
def law (k : Pick F 15) := ∏ v, prob (one v) (k v)

theorem factorM_pos (F : Type) [Field F] [NumberField F] (n : ℕ) : 0 < factorM F n :=
  Finset.prod_pos fun _ _ => localMass_pos _ _

theorem law_pos (k : Pick F 15) : 0 < law k :=
  Finset.prod_pos fun _ _ => prob_pos _ _

theorem weight_total (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∑ k : Pick F n, weightAll k = factorM F n := by
  exact (Fintype.prod_sum (κ := fun _ : InfinitePlace F => Digit n)
    (fun v => localWeight (one v))).symm

theorem law_eq (k : Pick F 15) : law k = weightAll k / factorM F 15 := by
  simp only [law,prob,weightAll,factorM,Finset.prod_div_distrib]

theorem law_total (F : Type) [Field F] [NumberField F] : ∑ k : Pick F 15, law k = 1 := by
  simp only [law_eq,← Finset.sum_div,weight_total,div_self (factorM_pos _ _).ne']

def boost (d : ℕ) := exp (0.28102 * d)

theorem boost_pos (d : ℕ) : 0 < boost d := exp_pos _

theorem boost_bound (p : Profile F) :
    factorM F 16 ^ 15 ≤ boost (Module.finrank ℚ F) ^ 8 * factorM F 15 ^ 16 := by
  have ht : ∑ v : InfinitePlace F, price (one v) ≤ 0.28102 * deg F := by
    rw [sum_by_place]
    norm_num [price]
    linarith only [p.complex, deg_eq F, deg_pos F]
  have hh := Finset.prod_le_prod₀ (s := univ)
    (fun v _ => pow_nonneg (localMass_pos 16 (one (F := F) v)).le 15)
    (fun v _ => mass_ineq (one v))
  rw [Finset.prod_pow,Finset.prod_mul_distrib,← exp_sum,Finset.prod_pow,
    ← Finset.mul_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [boost,← Real.exp_nat_mul,Real.exp_le_exp]
  change _ ≤ _ * (0.28102 * deg F)
  push_cast
  linarith

def scales (k : Pick F n) (v : InfinitePlace F) := rate (one v) (k v)
def tuned (c : index F → ℝ) (k : Pick F n) (i : index F) := c i / placeWeights F (scales k) i

theorem tuned_pos {c : index F → ℝ} (hc : ∀ i, 0 < c i) (k : Pick F n)
    (i : index F) : 0 < tuned c k i := by
  rw [tuned,at_place]
  exact div_pos (hc _) (rate_pos _ _)

private theorem scale_mass (k : Pick F n) (v : InfinitePlace F) :
    amp (k v) / √(scales k v ^ mult v) = localWeight (one v) (k v) := by
  unfold localWeight scales
  by_cases h : IsReal v
  · simp [one,mult,h]
  · simp only [one, decide_eq_false h, mult,ite_eq_right h,Real.sqrt_sq (rate_pos _ _).le]
    rfl

theorem tuned_mass {c : index F → ℝ} (hc : ∀ i, 0 < c i) (k : Pick F n) :
    ampAll k * mass (tuned c k) (1/128) = mass c (1/128) * weightAll k := by
  have he (i : index F) : 1/128 / tuned c k i = (1/128 / c i) * placeWeights F (scales k) i := by
    rw [tuned,div_div_eq_mul_div,mul_div_right_comm]
  have hp : 0 ≤ ∏ i, 1/128 / c i :=
    Finset.prod_nonneg fun i _ => div_nonneg (by norm_num) (hc i).le
  rw [mass,mass]
  simp only [he,Finset.prod_mul_distrib,prod_placeWeights,Real.sqrt_mul hp]
  rw [Real.sqrt_prod _ (fun v _ => pow_nonneg (show 0 ≤ scales k v from (rate_pos _ _).le) (mult v))]
  simp only [mul_inv,ampAll,weightAll,← scale_mass k,Finset.prod_div_distrib]
  ring

end PositiveUnits.Physical
