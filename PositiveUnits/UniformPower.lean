module

public import PositiveUnits.UniformInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Soundness of the rational-power and floor bounds
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Real
namespace PositiveUnits.Uniform.Cert

theorem prec_pos : 0 < (prec : ℝ) := by norm_num [prec]
theorem den_pos : 0 < (den : ℝ) := by norm_num [den]
theorem unit_pos : 0 < (unit : ℝ) := by norm_num [unit]

private theorem down_spec (a b p e : ℕ) (he : 0 < e) :
    b^p * down a b p e ^ e ≤ a^p * unit^e := by
  unfold down
  dsimp only
  split
  · assumption
  · simp [zero_pow he.ne']

private theorem up_spec (a b p e : ℕ) (hb : 0 < b) (he : 0 < e) :
    a^p * unit^e ≤ b^p * up a b p e ^ e := by
  unfold up
  dsimp only
  split
  · assumption
  · have h : 1 ≤ b^p := pow_pos hb _
    exact le_trans (Nat.le_succ _) ((le_self_pow₀ (by omega) he.ne').trans
      (le_mul_of_one_le_left (Nat.zero_le _) h))

private theorem root_pow (a b p e : ℕ) (he : 0 < e) :
    (((a:ℝ)/b)^((p:ℝ)/e))^e = (a:ℝ)^p / b^p := by
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne'),
    Real.rpow_natCast,div_pow]

theorem down_le (a b p e : ℕ) (hb : 0 < b) (he : 0 < e) :
    (down a b p e:ℝ) / unit ≤ ((a:ℝ)/b)^((p:ℝ)/e) := by
  have hu := unit_pos
  apply le_of_pow_le_pow_left₀ he.ne' (by positivity)
  rw [root_pow a b p e he,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ ((b:ℝ)^p)]
  exact_mod_cast down_spec a b p e he

theorem le_up (a b p e : ℕ) (hb : 0 < b) (he : 0 < e) :
    ((a:ℝ)/b)^((p:ℝ)/e) ≤ (up a b p e:ℝ) / unit := by
  have hu := unit_pos
  apply le_of_pow_le_pow_left₀ he.ne' (by positivity)
  rw [root_pow a b p e he,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ ((b:ℝ)^p)]
  exact_mod_cast up_spec a b p e hb he

theorem division (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ((a*c/b:ℕ):ℝ) / c ≤ (a:ℝ)/b ∧
    (a:ℝ)/b ≤ (((a*c/b:ℕ):ℝ)+1) / c := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : a*c < (a*c/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self (a*c) b,by exact_mod_cast h.le⟩

theorem binom_eq {n i : ℕ} (h : i ≤ n) : binom n i = n.choose i := by
  have hf (k) : fac k = Nat.factorial k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [fac,ih,Nat.factorial_succ]
  rw [binom,hf,hf,hf,Nat.choose_eq_factorial_div_factorial h]

theorem cast_total (f : ℕ → ℕ) (n : ℕ) :
    (total f n:ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i:ℝ))]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.cast_add,ih,sum_range_succ]

end PositiveUnits.Uniform.Cert
