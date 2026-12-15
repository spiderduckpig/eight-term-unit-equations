module

public import PositiveUnits.UniformBasis
public import PositiveUnits.UniformChecks
public import UnitDistance.Sqrt241.Numerics.RatLog

/-!
# Normalization of the dual transform

The mass bound uses the upper sum for the sixteenth power and
the lower sum for the fifteenth. No approximation is applied
to the linear combination of Gaussians itself.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Finset Real UnitDistance.Sqrt241.Numerics
open scoped Classical Real
namespace PositiveUnits.Uniform
open Cert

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

theorem real_mass (n : ℕ) : localMass n true = 1 / √(1+17*n) := by
  simp only [localMass,localWeight,rate,ite_true,← Finset.sum_div,amp_sum]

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
    (by positivity : 0 ≤ (1:ℝ)) (by norm_num : (0:ℝ) < 16) h) 15).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [show 1+17*(15:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

theorem mass_bounds {n : ℕ} (u : Digit n) :
    (weight u:ℝ) / prec ≤ localWeight false u ∧
      localWeight false u ≤ ((weight u:ℝ)+1) / prec := by
  have hh := division (2*coeff n u.1 u.2.1 u.2.2) (2000^n * sp u) prec
    (mul_pos (by positivity) (sp_pos u)) (by decide)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [show localWeight false u =
      2*(coeff n u.1 u.2.1 u.2.2 : ℝ)/(2000^n * (sp u:ℝ)) by
    simp only [localWeight,amp,rate,Bool.false_eq_true,ite_false]
    have := sp_pos u
    field_simp]
  exact hh

theorem low_bound : (low:ℝ)/prec ≤ localMass 15 false := by
  rw [low,grid_sum,sum_div]
  exact sum_le_sum fun u _ => (mass_bounds u).1

theorem high_bound (n : ℕ) : localMass n false ≤ (high n:ℝ)/prec := by
  rw [high,grid_sum,sum_div]
  exact sum_le_sum fun u _ => by simpa only [Nat.cast_add,Nat.cast_one] using (mass_bounds u).2

theorem mass_low :
    localMass 16 false ^ 15 ≤ exp (8*(2*0.45027625)) * localMass 15 false ^ 16 := by
  have he : (134536/100:ℝ) ≤ exp (8*(2*0.45027625)) := by
    have h := log_le_of_logHi_le (y := 134536/100) (hi := 720442/100000)
      (by norm_num) (by decide +kernel)
    push_cast at h
    rw [← log_le_iff_le_exp (by norm_num)]
    linarith only [h]
  have hp := prec_pos
  refine (pow_le_pow_left₀ (localMass_pos 16 false).le (high_bound 16) _).trans ?_
  refine le_trans ?_ (mul_le_mul he (pow_le_pow_left₀ (by positivity) low_bound 16)
    (by positivity) (exp_pos _).le)
  rw [low_eq,next_eq]
  norm_num [prec]

def price (b : Bool) : ℝ := if b then 1 else 2*0.45027625

theorem mass_ineq (b : Bool) :
    localMass 16 b ^ 15 ≤ exp (8*price b) * localMass 15 b ^ 16 := by
  cases b
  · exact mass_low
  · exact mass_high

end PositiveUnits.Uniform
