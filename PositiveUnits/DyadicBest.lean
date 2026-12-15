module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# A threshold formula for the best k values

The threshold can have ties. Only the positive parts of the differences
matter, so any choice among the ties gives the same total.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical

namespace PositiveUnits.Dyadic

variable {α : Type}

theorem best (f : α → ℝ) (s : Finset α) {k : ℕ} (hk : k ≤ s.card) :
    ∃ u : Finset α, u ⊆ s ∧ u.card = k ∧
      ∀ i ∈ u, ∀ j ∈ s, j ∉ u → f j ≤ f i := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,hmax⟩ := exists_max_image s f (card_pos.mp (by omega))
    obtain ⟨u,hu,hk',hh⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
    have hnu : a ∉ u := fun he => (mem_erase.mp (hu he)).1 rfl
    refine ⟨insert a u,insert_subset ha (hu.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hnu,hk']
    · intro i hi j hj hju
      rcases mem_insert.mp hi with rfl|hi'
      · exact hmax _ hj
      · exact hh i hi' j (mem_erase.mpr ⟨fun e => hju (e.symm ▸ mem_insert_self a u),hj⟩)
          (fun he => hju (mem_insert_of_mem he))

theorem threshold [Fintype α] (f : α → ℝ) {b : ℝ} (hb : ∀ i, b ≤ f i)
    (k : ℕ) (hp : 0 < k) (hk : k ≤ Fintype.card α) :
    ∃ (u : Finset α) (t : ℝ), u.card = k ∧ b ≤ t ∧
      (∑ i ∈ u, f i) = k*t + ∑ i, max (f i - t) 0 := by
  obtain ⟨u,_,hcard,hh⟩ := best f univ (by simpa using hk : k ≤ (univ : Finset α).card)
  obtain ⟨a,ha,hmin⟩ := exists_min_image u f (card_pos.mp (hcard.symm ▸ hp))
  have h₁ : (∑ i, max (f i - f a) 0) = ∑ i ∈ u, max (f i-f a) 0 := by
    symm
    exact sum_subset (subset_univ _) fun i hi hn =>
      max_eq_right (sub_nonpos.mpr (hh a ha i hi hn))
  have h₂ : (∑ i ∈ u, max (f i - f a) 0) = ∑ i ∈ u, (f i-f a) :=
    sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hmin i hi))
  refine ⟨u,f a,hcard,hb a,?_⟩
  rw [h₁,h₂,sum_sub_distrib,sum_const,hcard,nsmul_eq_mul]
  ring

end PositiveUnits.Dyadic
