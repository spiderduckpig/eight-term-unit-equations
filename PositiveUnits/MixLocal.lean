module

public import PositiveUnits.MomentTail

/-!
# Two local frequencies for the sixteenth moment

For a real place the rates are constant in j, so the extra factor
(1 + 2/5)^n cancels between the two moments. The complex rates are
31 + 99j in the lower test and 33 + 99j in the comparison integral.
Use a Boolean flag for local degree one.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Real Filter Topology Finset
open scoped Classical

namespace PositiveUnits.Mix

abbrev Digit (n : ℕ) := Fin (n+1)

def amp {n : ℕ} (j : Digit n) : ℝ := (n.choose j.val : ℝ) * (2/5:ℝ)^j.val

def frequency (b : Bool) : ℝ := if b then 17 else 2
def spacing (b : Bool) : ℝ := if b then 0 else 99

def rate {n : ℕ} (b : Bool) (j : Digit n) :=
  1 + frequency b * n + spacing b * j.val

theorem rate_pos {n : ℕ} (b : Bool) (j : Digit n) : 0 < rate b j := by
  cases b <;> simp [rate,frequency,spacing] <;> positivity

theorem rate_max (b : Bool) (j : Digit 15) : rate b j ≤ 2048 := by
  have hj : (j.val:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  cases b <;> norm_num [rate,frequency,spacing]
  linarith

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
    ∑ j : Digit n, amp j * x^j.val = (1 + 2/5*x)^n := by
  rw [add_comm (1:ℝ),add_pow,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,mul_pow]
  unfold amp
  ring

theorem real_mass (n : ℕ) : localMass n true = (1+2/5:ℝ)^n / √(1+17*n) := by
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
    (by positivity : 0 ≤ (1+2/5:ℝ)^16) (by norm_num : (0:ℝ) < 16) h) 15).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [show 1+17*(15:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

set_option maxHeartbeats 12000000 in
theorem mass_low :
    localMass 16 false ^ 15 ≤ exp (8*(2*0.28258)) * localMass 15 false ^ 16 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8*(2*0.28258)) 23) (by positivity))
  norm_num [localMass,localWeight,amp,rate,frequency,spacing,Digit,Fin.sum_univ_succ,
    Nat.choose,Finset.sum_range_succ,Nat.factorial]

def price (b : Bool) : ℝ := if b then 1 else 2*0.28258

theorem mass_ineq (b : Bool) :
    localMass 16 b ^ 15 ≤ exp (8*price b) * localMass 15 b ^ 16 := by
  cases b
  · exact mass_low
  · exact mass_high

def coeff (b : Bool) (j : Digit 15) := (1:ℝ)/256 + 1 / rate b j

theorem coeff_pos (b : Bool) (j : Digit 15) : 0 < coeff b j := by
  have := rate_pos b j
  unfold coeff
  positivity

def base (b : Bool) (j : Digit 15) := (128 * coeff b j)⁻¹

theorem base_pos (b : Bool) (j : Digit 15) : 0 < base b j := by
  unfold base
  have := coeff_pos b j
  positivity

def ratio (b : Bool) (σ : ℝ) := ∑ j : Digit 15, prob b j *
  base b j ^ ((if b then 1 else 2:ℝ)*σ)

theorem ratio_pos (b : Bool) (σ : ℝ) : 0 < ratio b σ :=
  sum_pos (fun j _ => mul_pos (prob_pos b j) (Real.rpow_pos_of_pos (base_pos _ _) _)) univ_nonempty

theorem ratio_real (σ : ℝ) : ratio true σ = 1 := by
  have h (j : Digit 15) : base true j = 1 := by norm_num [base,coeff,rate,frequency,spacing]
  simp only [ratio,h, Real.one_rpow,mul_one,prob_sum]

end PositiveUnits.Mix
