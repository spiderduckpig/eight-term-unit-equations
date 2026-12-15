module

public import PositiveUnits.IndependentTarget
public import PositiveUnits.MomentUpper
public import PositiveUnits.Discard

/-!
# The part of the eighth power supported on independent tuples

The upper bound uses the same symmetric Gaussian matrix as the
unrestricted proof. The error in the polynomial is bounded uniformly
in the frequency by the total weight of the excluded tuples.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Real MeasureTheory Finset
open scoped Real Classical

namespace PositiveUnits.Independent
open Moment

variable {ι α : Type*} [Fintype ι] [Fintype α]

def mainWave (a : α → ℝ) (y : α → Vec ι) (w : α → ℝ) :=
  wave (fun p : GoodIndex a => total y p.val) (fun p => weight w p.val)

theorem wave_error {D : ℕ} (hD : 0 < D) {a : α → ℝ}
    (ha : Function.Injective a) (hp : ∀ i, 0 < a i) (hsep : ∀ p, Both (a ∘ p) D)
    (y : α → Vec ι) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (ξ : Vec ι) :
    ‖wave y w ξ‖^8 ≤ ‖mainWave a y w ξ‖ + loss D * (∑ i, w i)^7 := by
  let f := fun p : Fin 8 → α => (weight w p : ℂ)*phase (total y p) ξ
  have he : wave y w ξ ^ 8 = mainWave a y w ξ + ∑ p : bad a, f p.val := by
    rw [wave_pow]
    exact (Fintype.sum_subtype_add_sum_subtype (fun p => Good (a ∘ p)) f).symm
  rw [← norm_pow,he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (le_trans ?_ (discarded hD ha hp hsep w hw hw'))
  refine sum_le_sum fun p _ => ?_
  have h₁ : 0 ≤ weight w p.val := prod_nonneg (fun _ _ => hw _)
  simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
  simp [weight,phase]

variable {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : ι → ℝ} {R : ℝ} {i : ι}

private theorem good_row (hc : ∀ j, 0 < c j)
    (hx : Eligible (fun a => (x a).val i) r)
    (hn : ¬ManyFull r (R^8)) (v : L) :
    (∑ p : GoodIndex (fun j => (x j).val i),
      gauss c (v.val - total (fun j => (x j).val) p.val)) ≤ R^8 * theta L c := by
  let a : α → ℝ := fun j => (x j).val i
  let s : GoodIndex a → L := fun p => ∑ j, x (p.val j)
  have hcard (w : L) : ((univ.filter fun p => v - s p = w).card : ℝ) ≤ R^8 := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (good_fiber_le hn (by positivity) a hx (v.val i - w.val i))
    intro p h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (mem_filter.mp h).2]
    simp [s,a]
  simpa only [s,total,Submodule.coe_sum] using row_mapped hc s v hcard

theorem good_upper (hc : ∀ j, 0 < c j) (hx : Eligible (fun a => (x a).val i) r)
    (hn : ¬ManyFull r (R^8)) (w : α → ℝ) :
    let U := mainWave (fun a => (x a).val i) (fun j => (x j).val) w
    Integrable (fun ξ => test c (1/128) ξ * ‖U ξ‖^2) ∧
    (∫ ξ, test c (1/128) ξ * ‖U ξ‖^2) ≤
      mass c (1/128) * (R^8 * theta L (fun j => 128*c j) * (∑ a, w a ^ 2)^8) := by
  let a : α → ℝ := fun j => (x j).val i
  let y := fun j => (x j).val
  let t := fun p : GoodIndex a => total y p.val
  let c' := fun j => 128*c j
  have hr (p : GoodIndex a) : ∑ q, gauss c' (t p - t q) ≤ R^8 * theta L c' := by
    have hc' (j) : 0 < c' j := mul_pos (by norm_num) (hc j)
    simpa only [t,total,y,Submodule.coe_sum] using good_row hc' hx hn (∑ j, x (p.val j))
  have H := upper_mapped hc t (fun p => weight w p.val) hr
  have hθ : 0 ≤ theta L c' := tsum_nonneg (fun _ => (gauss_pos _ _).le)
  refine ⟨H.1, H.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) hθ)) (mass_pos hc (by norm_num)).le)⟩
  rw [← weight_sum_sq]
  exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

end PositiveUnits.Independent
