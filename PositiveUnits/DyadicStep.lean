module

public import PositiveUnits.DyadicLine
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Interpolating coset indices while preserving a detector

For compact G fix an endomorphism s of order dividing two. The finite
quotients used in the application are 2-groups. Starting with an open
normal subgroup W of large index and a smaller fixed quotient defined
by O, descend by one central line in G/W coming from O. In particular
the new subgroup lies in O ⊔ W, so both detector conditions persist.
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

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem project_index (E : Subgroup G) (W : OpenNormalSubgroup G) :
    (E.map (QuotientGroup.mk' (W : Subgroup G))).index = (E ⊔ (W : Subgroup G)).index := by
  rw [index_map,QuotientGroup.ker_mk',MonoidHom.range_eq_top_of_surjective _
    (QuotientGroup.mk'_surjective _),index_top,mul_one]

theorem step (s : G →* G) (hs : ∀ x, s (s x) = x)
    (O W : OpenNormalSubgroup G) (ho : ∀ x ∈ O, s x ∈ O) (hw : ∀ x ∈ W, s x ∈ W)
    (h : IsPGroup 2 (G ⧸ (W : Subgroup G)))
    (hgt : (O : Subgroup G).index < (W : Subgroup G).index) (E : Subgroup G) :
    ∃ V : OpenNormalSubgroup G, (W : Subgroup G) < (V : Subgroup G) ∧
      (V : Subgroup G) ≤ (O : Subgroup G) ⊔ (W : Subgroup G) ∧
      (∀ x ∈ V, s x ∈ V) ∧
      (E ⊔ (W : Subgroup G)).index ≤ 2 * (E ⊔ (V : Subgroup G)).index := by
  let _ : (O : Subgroup G).FiniteIndex := finiteIndex_of_finite_quotient
  let p := QuotientGroup.mk' (W : Subgroup G)
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have he : p.ker = (W : Subgroup G) := QuotientGroup.ker_mk' _
  let A := (O : Subgroup G).map p
  have : A.Normal := O.isNormal'.map p hp
  have hn : A ≠ ⊥ := by
    intro h0
    have incl : (O : Subgroup G) ≤ (W : Subgroup G) := by
      intro x hx
      have hx' : p x ∈ A := ⟨x,hx,rfl⟩
      rw [h0,mem_bot] at hx'
      exact (QuotientGroup.eq_one_iff _).mp hx'
    exact hgt.not_ge (index_antitone incl)
  have hds : (W : Subgroup G) ≤ (p.comp s).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr (hw x hx)
  let d := QuotientGroup.lift _ (p.comp s) hds
  have hd (x) : d (p x) = p (s x) := rfl
  have hd2 (x) : d (d x) = x := by
    obtain ⟨y,rfl⟩ := hp x
    rw [hd,hd,hs]
  have hdA (x) (hx : x ∈ A) : d x ∈ A := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨s y,ho _ hy,(hd _).symm⟩
  obtain ⟨T,ht,ht2,hle,hfix⟩ := fixed_line h A hn d hd2 hdA
  let U := T.comap p
  have hlu : (W : Subgroup G) ≤ U := by
    intro x hx
    change p x ∈ T
    rw [show p x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact T.one_mem
  have hu : IsOpen (U : Set G) := Subgroup.isOpen_mono hlu W.isOpen
  let V : OpenNormalSubgroup G := ⟨⟨U,hu⟩,ht.comap p⟩
  refine ⟨V,lt_of_le_of_ne hlu ?_,?_,?_,?_⟩
  · change (W : Subgroup G) ≠ U
    intro heq
    have hbot : T = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨y,rfl⟩ := hp x
      have hy : y ∈ U := hx
      rw [← heq] at hy
      exact mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hy)
    rw [hbot] at ht2
    simp at ht2
  · have hle' := comap_mono (f:=p) hle
    change T.comap p ≤ (O : Subgroup G) ⊔ (W : Subgroup G)
    simpa only [A,comap_map_eq,he] using hle'
  · intro x hx
    change p (s x) ∈ T
    rw [← hd,hfix _ hx]
    exact hx
  · have hu' : ((E.map p) ⊔ T).comap p = E ⊔ (V : Subgroup G) := by
      rw [← comap_sup_eq _ _ _ hp,comap_map_eq,he,sup_assoc,sup_of_le_right hlu]
    have hn := at_most_two (E.map p) T ht2
    rw [← index_comap_of_surjective (E.map p) hp,comap_map_eq,he,
      ← index_comap_of_surjective ((E.map p) ⊔ T) hp,hu'] at hn
    exact hn

end PositiveUnits.Dyadic
