module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import UnitDistance.Sqrt241.Numerics.RatLog

/-!
# Sharpen the lower polygon for log Γ(1/8)

The initial comparison at 512 is the same as in Gamma. After that
we sum a telescoping lower bound for the increments of the polygon.
-/

@[expose] public section
noncomputable section
open Real Real.BohrMollerup UnitDistance.Sqrt241.Numerics
namespace PositiveUnits.Uniform

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

private def prod8 : ℕ → ℕ
  | 0 => 1
  | n+1 => prod8 n * (1 + 8*n)

private theorem prod8_pos (n : ℕ) : 0 < prod8 n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [prod8]; positivity

private theorem prod8_eq (n : ℕ) :
    ∏ m ∈ Finset.range n, (1/8 + (m : ℝ)) = (prod8 n : ℝ) / 8^n := by
  induction n with
  | zero => simp [prod8]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, prod8, pow_succ]
    push_cast
    ring

private theorem ratio_integer :
    3453853 * prod8 513 ≤ 1000000 * (Nat.factorial 512 * 8^513) := by
  decide +kernel

private theorem ratio_lower (n : ℕ)
    (h : 3453853 * prod8 (n+1) ≤ 1000000 * (Nat.factorial n * 8^(n+1))) :
    (3453853:ℝ) / 1000000 ≤
      (Nat.factorial n : ℝ) / (∏ m ∈ Finset.range (n+1), (1/8 + (m:ℝ))) := by
  rw [prod8_eq, div_div_eq_mul_div, div_le_div_iff₀ (by norm_num)
    (Nat.cast_pos.mpr (prod8_pos _)), mul_comm _ (1000000:ℝ)]
  exact_mod_cast h

private theorem gamma_fe {y : ℝ} (hy : 0 < y) :
    (log ∘ Gamma) (y + 1) = (log ∘ Gamma) y + log y := by
  simp only [Function.comp_apply, Gamma_add_one hy.ne',
    log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm]

private theorem gamma_sequence {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) :
    x * log n + log ((Nat.factorial n : ℝ) /
      (∏ m ∈ Finset.range (n+1), (x + (m:ℝ)))) ≤ log (Gamma x) := by
  have h := ge_logGammaSeq convexOn_log_Gamma (fun {_} hy => gamma_fe hy) hx hn
  have hp : 0 < ∏ m ∈ Finset.range (n+1), (x + (m:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  rw [log_div (by positivity) hp.ne', log_prod (fun _ _ => by positivity), ← add_sub_assoc]
  simpa only [Function.comp_apply, Gamma_one, log_one, zero_add, logGammaSeq] using h

def polygon (n : ℕ) :=
  (1/8:ℝ) * log n + log ((Nat.factorial n : ℝ) /
    (∏ m ∈ Finset.range (n+1), (1/8+(m:ℝ))))

set_option exponentiation.threshold 600 in
private theorem start : (201928:ℝ)/100000 ≤ polygon 512 := by
  have hl := log_ge_of_le_logLo (y := 3453853 / 1000000) (lo := 12394904 / 10000000)
    (by norm_num) (by decide +kernel)
  have hn := log_ge_of_le_logLo (y := 512) (lo := 62383246 / 10000000)
    (by norm_num) (by decide +kernel)
  push_cast at hl hn
  have hr := hl.trans (log_le_log (by norm_num) (ratio_lower 512 ratio_integer))
  unfold polygon
  norm_num only [Nat.cast_ofNat]
  linarith only [hr,hn]

private theorem increment (n : ℕ) (hn : 512 ≤ n) :
    0.062 * (1/(n:ℝ) - 1/(n+1:ℝ)) ≤ polygon (n+1) - polygon n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < ∏ m ∈ Finset.range (n+1), (1/8+(m:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have he : polygon (n+1) - polygon n =
      1/8 * log (1+1/(n:ℝ)) - log (1+1/(8*((n:ℝ)+1))) := by
    have h1 : 1+1/(n:ℝ) = (n+1:ℝ)/n := by field_simp
    have h2 : 1+1/(8*((n:ℝ)+1)) = (1/8+((n:ℝ)+1))/(n+1) := by field_simp; ring
    unfold polygon
    rw [Finset.prod_range_succ (n:=n+1),Nat.factorial_succ,h1,h2]
    push_cast
    rw [log_div (by positivity) (by positivity),log_div (by positivity) hq.ne',
      log_div (by positivity) hp.ne',log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul hq.ne' (by positivity)]
    ring
  rw [he]
  have h1 := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1/n by positivity)
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1+1/(8*((n:ℝ)+1)))
  have h3 : 0.062 * (1/(n:ℝ) - 1/(n+1:ℝ)) ≤
      1/8 * (2*(1/n)/(1/n+2)) - 1/(8*(n+1)) := by
    field_simp
    linarith only [hh]
  linarith only [h1,h2,h3]

private theorem polygon_bound (n : ℕ) (hn : 512 ≤ n) :
    (201928:ℝ)/100000 + 0.062 * (1/512 - 1/(n:ℝ)) ≤ polygon n := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat,sub_self,mul_zero,add_zero]
    exact start
  | succ n hn ih =>
    push_cast
    linarith only [ih,increment n hn]

theorem gamma_bound : (20194:ℝ)/10000 < log (Gamma (1/8)) := by
  have h := gamma_sequence (by norm_num : (0:ℝ) < 1/8) 262144 (by decide)
  change polygon 262144 ≤ _ at h
  refine lt_of_lt_of_le ?_ ((polygon_bound 262144 (by decide)).trans h)
  norm_num

end PositiveUnits.Uniform
