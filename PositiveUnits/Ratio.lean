module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! The local geometric series and its logarithm. -/
@[expose] public section
noncomputable section
namespace PositiveUnits

def ratio (σ : ℝ) (q : ℕ) : ℝ := (q : ℝ) ^ (-(2 * σ))

theorem ratio_bounds {σ : ℝ} (hs : 0 < σ) {q : ℕ} (hq : 1 < q) :
    0 < ratio σ q ∧ ratio σ q < 1 := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_lt_one_of_one_lt_of_neg h (by linarith)⟩

def gain (σ : ℝ) (q : ℕ) := - Real.log (1 - ratio σ q)

end PositiveUnits
