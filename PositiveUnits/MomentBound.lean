module

public import PositiveUnits.MomentLower
public import PositiveUnits.MomentUpper

/-!
# Counting at two Gaussian scales

The factor exp(0.2863 d) in the eighth root is compensated by
128^(σd) on changing variables in the Mellin integral.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Real MeasureTheory Finset
open scoped Real Classical

namespace PositiveUnits.Moment

variable {ι α : Type*} [Fintype ι] [Fintype α]
    {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : ι → ℝ} {R : ℝ}

def inflation (d : ℕ) := exp (2863/10000 * d)

theorem one_le_inflation (d : ℕ) : 1 ≤ inflation d :=
  one_le_exp_iff.mpr (by positivity)

theorem K_pow (d : ℕ) : K^d ≤ inflation d ^ 8 := by
  apply (Real.log_le_log_iff (pow_pos K_pos _) (pow_pos (exp_pos _) _)).mp
  rw [log_pow, log_pow, log_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left K_bound.le (Nat.cast_nonneg (α := ℝ) d)]

private theorem cancel {Z m B : ℝ} (hz : 0 ≤ Z) (hm : 0 < m)
    (hb : 0 ≤ B) (h : (m*Z)^16 ≤ m^16 * B * Z^8) : Z^8 ≤ B := by
  rcases eq_or_lt_of_le hz with h0|hp
  · simpa [← h0] using hb
  apply le_of_mul_le_mul_left _ (show 0 < m^16 * Z^8 by positivity)
  convert h using 1 <;> ring

theorem finite_bound (hc : ∀ i, 0 < c i) (hx : Admissible x r)
    (hn : ¬Many 8 r (R^8)) :
    (∑ a, gauss c (x a).val)^8 ≤
      (R * inflation (Fintype.card ι))^8 * theta L (fun i => 128*c i) := by
  let y := fun i => (x i).val
  let w := fun a => gauss (fun i => c i / 2) (y a)
  let Z := ∑ a, gauss c (y a)
  let θ := theta L (fun i => 128*c i)
  have hs (a : α) : w a * w a = gauss c (y a) := by
    simp only [w, gauss, ← exp_add, energy, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    ring
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => (gauss_pos _ _).le
  have hθ : 0 ≤ θ := tsum_nonneg fun _ => (gauss_pos _ _).le
  have hm := mass_pos hc (by norm_num : (0:ℝ) < 2)
  have hu := mass_pos hc (by norm_num : (0:ℝ) < 4095/1920)
  obtain ⟨hi,he⟩ := test_wave hc (by norm_num : (0:ℝ) < 2) y w
  have hw : (∑ i, w i ^ 2) = Z := sum_congr rfl fun i _ => by rw [sq,hs]
  have hw' : (∑ i, w i * gauss (fun j => c j / 2) (y i)) = Z :=
    sum_congr rfl fun i _ => hs i
  rw [hw'] at he
  obtain ⟨hj,hj'⟩ := moment_upper hc hx hn w
  rw [hw] at hj'
  have h := test_lower hc _ hi hj (he.symm ▸ mul_nonneg hm.le hz)
  rw [he] at h
  apply cancel hz hm (by positivity)
  refine (h.trans (mul_le_mul_of_nonneg_right hj' (pow_pos hu 15).le)).trans ?_
  calc
    _ = mass c (1/128) * mass c (4095/1920)^15 * (R^8 * θ * Z^8) := by ring
    _ = mass c 2^16 * K^(Fintype.card ι) * (R^8 * θ * Z^8) := by rw [masses hc]
    _ ≤ mass c 2^16 * inflation (Fintype.card ι)^8 * (R^8 * θ * Z^8) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (K_pow _) (by positivity)) (by positivity)
    _ = _ := by ring

end PositiveUnits.Moment
