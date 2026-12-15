module

public import PositiveUnits.ShortRelation
public import PositiveUnits.Branches
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option

/-!
# Removing all dependent tuples

The three possible labels for each relation and the remaining seven
inputs recover the missing one. This gives an injection, including in
the weighted setting. It bounds the entire mass removed from the Fourier
polynomial by the seventh power of the first moment times a polynomial.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset Real
open scoped Classical

namespace PositiveUnits.Independent

def Both (x : Inputs) (D : ℕ) : Prop :=
  Separated x D ∧ Separated (fun i => log (normed x i)) D

abbrev Test (D : ℕ) := Fin 8 × (Fin 8 → Fin (2*size D + 1)) × Option Bool

def coeff {D : ℕ} (t : Test D) (i : Fin 8) : ℤ := ((t.2.1 i).val:ℤ) - size D

def fires {D : ℕ} (t : Test D) (x : Inputs) : Prop :=
  coeff t t.1 ≠ 0 ∧ hit t.1 (coeff t) x t.2.2

private theorem detects {D : ℕ} (hD : 0 < D) {x : Inputs} (hsep : Both x D)
    (h : ¬Good x) : ∃ t : Test D, fires t x := by
  have h₀ : ∃ c : Coeff, c ≠ 0 ∧ (∀ i, (c i).natAbs < size D) ∧
      (∑ i, c i • x i = 0 ∨ ∑ i, c i • log (normed x i) = 0) := by
    rcases not_and_or.mp h with ha|hb
    · obtain ⟨c,hc,hb,he⟩ := short_relation hD hsep.1 ha
      exact ⟨c,hc,hb,Or.inl he⟩
    · obtain ⟨c,hc,hl,he⟩ := short_relation hD hsep.2 hb
      exact ⟨c,hc,hl,Or.inr he⟩
  obtain ⟨c,hc,hl,he⟩ := h₀
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  let v : Fin 8 → Fin (2*size D + 1) := fun i => ⟨(c i + size D).toNat,by
    have := hl i
    omega⟩
  have hv (b : Option Bool) : coeff (D := D) (j,v,b) = c := by
    funext i
    have := hl i
    change (((c i + size D).toNat:ℤ) - size D) = c i
    omega
  rcases he with ha|hb
  · refine ⟨(j,v,none),?_⟩
    unfold fires
    rw [hv]
    exact ⟨hj,ha⟩
  · refine ⟨(j,v,some (decide (side j c x))),?_⟩
    unfold fires
    rw [hv]
    exact ⟨hj,hb,rfl⟩

def loss (D : ℕ) : ℝ := 24 * (2*(size D:ℝ) + 1)^8

private theorem test_count (D : ℕ) : (Fintype.card (Test D) : ℝ) = loss D := by
  simp only [Test, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_option, Fintype.card_bool, loss]
  push_cast
  ring

variable {α : Type*} [Fintype α]

abbrev bad (a : α → ℝ) := {p : Fin 8 → α // ¬Good (a ∘ p)}

theorem discarded {D : ℕ} (hD : 0 < D) {a : α → ℝ}
    (ha : Function.Injective a) (hp : ∀ i, 0 < a i) (hsep : ∀ p, Both (a ∘ p) D)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    (∑ p : bad a, ∏ i, w (p.val i)) ≤ loss D * (∑ i, w i)^7 := by
  choose t ht using fun p : bad a => detects hD (hsep p.val) p.property
  let f : bad a → Test D × (Fin 7 → α) := fun p =>
    (t p, fun i => p.val ((t p).1.succAbove i))
  have hf : Function.Injective f := by
    intro p q h
    have he : t p = t q := congrArg Prod.fst h
    have hr : (fun i : Fin 7 => p.val ((t p).1.succAbove i)) =
        (fun i => q.val ((t q).1.succAbove i)) := congrArg Prod.snd h
    rw [he] at hr
    have h₁ := ht p
    rw [he] at h₁
    apply Subtype.ext
    funext i
    rcases Fin.eq_self_or_eq_succAbove (t q).1 i with rfl|⟨j,rfl⟩
    · apply ha
      exact hit_injective (t q).1 (coeff (t q)) h₁.1
        (fun i => hp (p.val i)) (fun i => hp (q.val i))
        (fun j => congrArg a (congrFun hr j)) _ h₁.2 (ht q).2
    · exact congrFun hr j
  let g := fun v : Test D × (Fin 7 → α) => ∏ i, w (v.2 i)
  have he : (∑ v, g v) = loss D * (∑ i, w i)^7 := by
    have h7 : (∑ u : Fin 7 → α, ∏ i, w (u i)) = (∑ i, w i)^7 := by
      have e := Fintype.prod_sum (fun _ : Fin 7 => w)
      simpa using e.symm
    rw [Fintype.sum_prod_type]
    simp only [g,h7,sum_const,card_univ,nsmul_eq_mul,test_count]
  rw [← he]
  refine sum_le_sum_of_injOn f hf.injOn (subset_univ _) ?_ ?_
  · intro p _
    rw [Fin.prod_univ_succAbove _ (t p).1]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => hw _) (hw' _)
  · exact fun _ _ _ => prod_nonneg fun _ _ => hw _

end PositiveUnits.Independent
