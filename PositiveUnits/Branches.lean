module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Fixing seven inputs in a multiplicative relation

For a positive sum x+s, any fixed relation involving x becomes
a log x − b log (x+s) = C. Its derivative has affine numerator.
The sign of that numerator distinguishes the possible roots.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Finset
open scoped Classical

namespace PositiveUnits.Independent

private theorem different {a b s u v : ℝ} (ha : a ≠ 0) (hs : 0 < s)
    (hu : 0 < u) (huv : u < v)
    (he : a*log u - b*log (u+s) = a*log v - b*log (v+s)) :
    ¬ ((a-b)*u + a*s ≤ 0 ↔ (a-b)*v + a*s ≤ 0) := by
  let f := fun t : ℝ => a*log t - b*log (t+s)
  let g := fun t : ℝ => a*t⁻¹ - b*(t+s)⁻¹
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have h := ((hasDerivAt_id' t).add_const s).log (by positivity)
    rw [one_div] at h
    exact ((hasDerivAt_log ht.ne').const_mul a).sub (h.const_mul b)
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) huv
    (fun t ht => (hd _ (hu.trans_le ht.1)).continuousAt.continuousWithinAt)
    he (fun t ht => hd _ (hu.trans ht.1))
  have hxp : 0 < x := hu.trans hx.1
  have hz : (a-b)*x + a*s = 0 := by
    unfold g at hg
    field_simp at hg
    linarith
  intro hh
  rcases lt_trichotomy a b with h|h|h
  · have h₁ := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hx.1)
    have h₂ := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hx.2)
    linarith only [h₁,hz,hh.mpr (by linarith only [h₂,hz])]
  · rw [← h,sub_self,zero_mul,zero_add] at hz
    exact mul_ne_zero ha hs.ne' hz
  · have h₁ := mul_pos (sub_pos.mpr h) (sub_pos.mpr hx.1)
    have h₂ := mul_pos (sub_pos.mpr h) (sub_pos.mpr hx.2)
    linarith only [h₂,hz,hh.mp (by linarith only [h₁,hz])]

theorem branch_eq {a b s u v : ℝ} (ha : a ≠ 0) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v)
    (he : a*log u - b*log (u+s) = a*log v - b*log (v+s))
    (hh : (a-b)*u + a*s ≤ 0 ↔ (a-b)*v + a*s ≤ 0) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exact (different ha hs hu h he hh).elim
  · exact h
  · exact (different ha hs hv h he.symm hh.symm).elim

abbrev Inputs := Fin 8 → ℝ
abbrev Coeff := Fin 8 → ℤ

def normed (x : Inputs) (i : Fin 8) := x i / ∑ j, x j

def Good (x : Inputs) : Prop :=
  LinearIndependent ℤ x ∧ LinearIndependent ℤ (fun i => log (normed x i))

def order (c : Coeff) : ℝ := ∑ i, (c i : ℝ)

def rest (j : Fin 8) (x : Inputs) : ℝ := ∑ i : Fin 7, x (j.succAbove i)

def side (j : Fin 8) (c : Coeff) (x : Inputs) : Prop :=
  (c j - order c) * x j + (c j : ℝ) * rest j x ≤ 0

/-- The three labels are a linear relation and the two branches of a
multiplicative relation. -/
def hit (j : Fin 8) (c : Coeff) (x : Inputs) (l : Option Bool) : Prop :=
  match l with
  | none => ∑ i, c i • x i = 0
  | some b => (∑ i, c i • log (normed x i)) = 0 ∧ decide (side j c x) = b

private theorem isolate (j : Fin 8) (c : Coeff) (x : Inputs) (hx : ∀ i, 0 < x i)
    (h : ∑ i, c i • log (normed x i) = 0) :
    (c j : ℝ)*log (x j) - order c * log (x j + rest j x) =
      -∑ i : Fin 7, (c (j.succAbove i) : ℝ) * log (x (j.succAbove i)) := by
  have hp : 0 < ∑ i, x i := sum_pos (fun _ _ => hx _) univ_nonempty
  simp only [normed, Real.log_div (hx _).ne' hp.ne', zsmul_eq_mul, mul_sub, sum_sub_distrib,
    ← Finset.sum_mul] at h
  rw [Fin.sum_univ_succAbove (fun i => (c i:ℝ)*log (x i)) j,
    Fin.sum_univ_succAbove x j] at h
  unfold rest order
  linarith

theorem hit_injective (j : Fin 8) (c : Coeff) (hc : c j ≠ 0)
    {x y : Inputs} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : ∀ i : Fin 7, x (j.succAbove i) = y (j.succAbove i))
    (l : Option Bool) (h₁ : hit j c x l) (h₂ : hit j c y l) : x j = y j := by
  have ha : (c j : ℝ) ≠ 0 := by exact_mod_cast hc
  cases l with
  | none =>
    simp only [hit, zsmul_eq_mul] at h₁ h₂
    rw [Fin.sum_univ_succAbove _ j] at h₁ h₂
    simp only [h] at h₁
    exact mul_left_cancel₀ ha (add_right_cancel (h₁.trans h₂.symm))
  | some b =>
    simp only [hit] at h₁ h₂
    have hs : rest j x = rest j y := sum_congr rfl fun i _ => h i
    have he := isolate j c x hx h₁.1
    rw [hs] at he
    simp only [h] at he
    apply branch_eq ha (show 0 < rest j y from sum_pos (fun _ _ => hy _) univ_nonempty)
      (hx j) (hy j) (he.trans (isolate j c y hy h₂.1).symm)
    have h' : side j c x ↔ side j c y := by
      simpa using h₁.2.trans h₂.2.symm
    unfold side at h'
    rwa [hs] at h'

end PositiveUnits.Independent
