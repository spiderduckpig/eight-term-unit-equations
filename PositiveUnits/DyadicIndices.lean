module

public import PositiveUnits.DyadicStep

/-!
# No gaps between sufficiently large powers of two

Allow a possibly nonnormal subgroup E in the index. The original large
layer theorem only gives arbitrarily large indices. Minimize the index
of the ambient quotient where the selected index is at least the target.
One central step rules out an overshoot.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Subgroup
open scoped Classical

namespace PositiveUnits.Dyadic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

structure Valid (K D : Subgroup G) (s : G →* G) (W : OpenNormalSubgroup G) : Prop where
  low : K ≤ (W : Subgroup G)
  stable : ∀ x ∈ W, s x ∈ W
  high : (W : Subgroup G) ≤ D

theorem all_indices (K D E : Subgroup G) (s : G →* G) (hs : ∀ x, s (s x) = x)
    (two : ∀ W, Valid K D s W → IsPGroup 2 (G ⧸ (W : Subgroup G)))
    (many : ∀ n : ℕ, ∃ W, Valid K D s W ∧ n ≤ (E ⊔ (W : Subgroup G)).index) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ W, Valid K D s W ∧ (E ⊔ (W : Subgroup G)).index = 2^k := by
  obtain ⟨O,ho,_⟩ := many 0
  refine ⟨(O : Subgroup G).index,?_⟩
  intro k hk
  have hO : (O : Subgroup G).index ≤ 2^k := hk.trans (Nat.lt_two_pow_self (n:=k)).le
  let P := fun n : ℕ => ∃ W, Valid K D s W ∧ 2^k ≤ (E ⊔ (W : Subgroup G)).index ∧
      (W : Subgroup G).index = n
  have ex : ∃ n, P n := by
    obtain ⟨W,hw,ht⟩ := many (2^k)
    exact ⟨_,W,hw,ht,rfl⟩
  obtain ⟨W,hw,ht,hm⟩ := Nat.find_spec ex
  let _ : (W : Subgroup G).FiniteIndex := finiteIndex_of_finite_quotient
  have hp := two W hw
  refine ⟨W,hw,le_antisymm ?_ ht⟩
  by_contra! hgt
  have hstep := lt_of_le_of_lt hO hgt
  have hwo := hstep.trans_le (index_antitone (le_sup_right :
    (W : Subgroup G) ≤ E ⊔ (W : Subgroup G)))
  obtain ⟨V,hwv,hle,hv,hc⟩ := step s hs O W ho.stable hw.stable hp hwo E
  have hv' : Valid K D s V :=
    ⟨hw.low.trans hwv.le,hv,hle.trans (sup_le ho.high hw.high)⟩
  have hh : 2^k ≤ (E ⊔ (V : Subgroup G)).index := by
    obtain ⟨j,hj⟩ := hp.index (E.map (QuotientGroup.mk' (W : Subgroup G)))
    rw [project_index E W] at hj
    rw [hj] at hgt hc
    have hk' : k < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
    have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans hc
    rw [pow_succ] at hh
    omega
  have hx : Nat.find ex ≤ (V : Subgroup G).index :=
    Nat.find_min' ex ⟨V,hv',hh,rfl⟩
  rw [← hm] at hx
  exact (index_strictAnti hwv).not_ge hx

end PositiveUnits.Dyadic
