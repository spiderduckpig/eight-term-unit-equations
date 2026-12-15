module

public import PositiveUnits.Finite
public import PositiveUnits.Marked
public import UnitDistance.Upstream.AINTLIB.CompletedZeta.MellinAgreement

/-!
# A positive representative from each pair of opposite generators

The signs are chosen separately at the distinguished real place. Uniqueness
in Dirichlet's theorem keeps the full integer grid of unit translations.
-/
@[expose] public section
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open DedekindResidue MeasureTheory
open scoped Classical nonZeroDivisors Real ENNReal
namespace PositiveUnits

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev RealPlace (F : Type) [Field F] [NumberField F] :=
  {w : InfinitePlace F // IsReal w}
abbrev Grid (F : Type) [Field F] [NumberField F] := Fin (rank F) → ℤ

variable {F : Type} [Field F] [NumberField F] {S I : Type} [Fintype S]

structure Seeds (P : S → Place F) (J : NZ F) (e : I → S → ℕ) where
  x : I → 𝓞 F
  nz : ∀ i, x i ≠ 0
  gen : ∀ i, Ideal.span {x i} = (marked P (e i)).val * J.val

variable {P : S → Place F} {J : NZ F} {e : I → S → ℕ}

theorem seeds_of_class (h : ∀ i, ClassGroup.mk0 (marked P (e i)) = (ClassGroup.mk0 J)⁻¹) :
    Nonempty (Seeds P J e) := by
  choose x hx hgen using fun i => generator_of_class (J := marked P (e i) * J)
    (by rw [map_mul, h i, inv_mul_cancel])
  exact ⟨⟨x, hx, hgen⟩⟩

namespace Seeds

variable (A : Seeds P J e) (w : RealPlace F)

def raw (p : I × Grid F) : 𝓞 F := (unitProd F p.2).val * A.x p.1

def point (p : I × Grid F) : 𝓞 F :=
  if 0 < value (embedding_of_isReal w.2) (A.raw p) then A.raw p else -A.raw p

theorem raw_ne (p : I × Grid F) : A.raw p ≠ 0 :=
  mul_ne_zero (unitProd F p.2).ne_zero (A.nz _)

theorem point_pos (p : I × Grid F) : 0 < value (embedding_of_isReal w.2) (A.point w p) := by
  unfold point
  split
  · assumption
  · rename_i h
    have hn := lt_of_le_of_ne (le_of_not_gt h) (value_ne (embedding_of_isReal w.2) (A.raw_ne p))
    simpa [value] using neg_pos.mpr hn

theorem point_ne (p : I × Grid F) : A.point w p ≠ 0 := by
  unfold point
  split <;> simp [A.raw_ne]

theorem point_gen (p : I × Grid F) :
    Ideal.span {A.point w p} = (marked P (e p.1)).val * J.val := by
  have hu : Ideal.span {(unitProd F p.2).val} = 1 := by
    rw [Ideal.one_eq_top, Ideal.span_singleton_eq_top]
    exact (unitProd F p.2).isUnit
  have hr : Ideal.span {A.raw p} = (marked P (e p.1)).val * J.val := by
    unfold raw
    rw [← Ideal.span_singleton_mul_span_singleton, hu, one_mul, A.gen]
  unfold point
  split <;> simpa only [Ideal.span_singleton_neg] using hr

theorem point_injective (hp : Function.Injective P) (he : Function.Injective e) :
    Function.Injective (A.point w) := by
  rintro ⟨i,m⟩ ⟨j,n⟩ h
  have hgen := congrArg (fun a => Ideal.span ({a} : Set (𝓞 F))) h
  rw [A.point_gen, A.point_gen] at hgen
  have hij : i = j := he (marked_injective P hp (Subtype.ext
    (mul_right_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp J.property) hgen)))
  subst j
  have hsign : A.raw (i,m) = A.raw (i,n) ∨ A.raw (i,m) = -A.raw (i,n) := by
    unfold point at h
    split at h <;> split at h <;> first
      | exact Or.inl h
      | exact Or.inr h
      | exact Or.inl (neg_injective h)
      | exact Or.inr (neg_eq_iff_eq_neg.mp h)
  have hmn : m = n := by
    apply unitProd_eq_sign
    rcases hsign with h|h
    · exact Or.inl (Units.ext (mul_right_cancel₀ (A.nz i) h))
    · right
      apply Units.ext
      change _ = -(unitProd F n).val
      apply mul_right_cancel₀ (A.nz i)
      rw [neg_mul]
      exact h
  rw [hmn]

theorem point_mem (p : I × Grid F) : A.point w p ∈ J.val := by
  rw [← Ideal.span_singleton_le_iff_mem, A.point_gen]
  exact Ideal.mul_le_right

def vec (p : I × Grid F) : idealZLattice F (FractionalIdeal.mk0 F J) :=
  ⟨embeddingCoords F (A.point w p : F),
    (mem_idealZLattice F _ _).mpr ⟨_, by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨_, A.point_mem w p, rfl⟩, rfl⟩⟩

theorem vec_apply (p : I × Grid F) : (A.vec w p).val (Sum.inl w) =
    value (embedding_of_isReal w.2) (A.point w p) :=
  embeddingCoords_isReal F _ w

theorem eligible (hp : Function.Injective P) (he : Function.Injective e) :
    Eligible (fun p => (A.vec w p).val (Sum.inl w)) (rank F + Fintype.card S + 1) := by
  have hinj : Function.Injective (fun p => (A.vec w p).val (Sum.inl w)) := by
    intro p q h
    simp only [A.vec_apply, value] at h
    exact A.point_injective w hp he (RingOfIntegers.coe_injective
      ((embedding_of_isReal w.2).injective h))
  obtain ⟨s, z, hs, hz⟩ := log_cover P (embedding_of_isReal w.2) J
  refine ⟨hinj, ?_, ?_, s, z,
    Nat.add_le_add_right hs 1, ?_⟩
  · intro p
    simp only [A.vec_apply]
    exact A.point_pos w p
  · refine ⟨(embedding_of_isReal w.2).fieldRange, ⟨F,inferInstance,inferInstance,
      embedding_of_isReal w.2,?_,rfl⟩,?_⟩
    · have h₁ := card_add_two_mul_card_eq_rank F
      have h₂ := card_eq_nrRealPlaces_add_nrComplexPlaces F
      unfold rank
      omega
    · intro p
      simp only [A.vec_apply]
      exact (embedding_of_isReal w.2).mem_fieldRange_self _
  · intro p
    simp only [A.vec_apply]
    exact hz _ _ (A.point_ne w p) (A.point_gen w p)

theorem admissible (hp : Function.Injective P) (he : Function.Injective e) :
    Admissible (A.vec w) (rank F + Fintype.card S + 1) := by
  have hel := A.eligible w hp he
  exact ⟨fun a b h => hel.1 (by dsimp only; rw [h]), Sum.inl w, hel⟩

theorem gauss_vec (t : ℝ) (u : logSpace F) (p : I × Grid F) :
    gauss (placeWeights F (heckeWeights F t u)) (A.vec w p).val =
      gaussTerm F t (u + logEmbedding F (Additive.ofMul (unitProd F p.2)))
        (embeddingCoords F (A.x p.1 : F)) := by
  have hs := gaussTerm_unit_smul F t u (unitProd F p.2) (A.x p.1 : F)
  rw [unitSMul_smul, ← map_mul, euclidMixedEquiv_symm_mixedEmbedding] at hs
  rw [← hs]
  change gauss _ (embeddingCoords F (A.point w p : F)) = _
  have hr : (A.raw p : F) = algebraMap (𝓞 F) F (unitProd F p.2).val * (A.x p.1 : F) :=
    map_mul (algebraMap (𝓞 F) F) _ _
  rw [← hr]
  simp only [gauss, energy, ← neg_mul, gaussTerm,
    sum_placeWeights_embeddingCoords_sq]
  unfold point
  split
  · rfl
  · have hn (v : InfinitePlace F) (x : 𝓞 F) : v ((-x : 𝓞 F) : F) = v (x : F) := by
      rw [← norm_embedding_eq, ← norm_embedding_eq]
      change ‖v.embedding (algebraMap (𝓞 F) F (-x))‖ = ‖v.embedding (algebraMap (𝓞 F) F x)‖
      rw [map_neg, map_neg, norm_neg]
    simp only [hn]

theorem norm_x (i : I) :
    ((|Algebra.norm ℚ (A.x i : F)| : ℚ) : ℝ) =
      (Ideal.absNorm (marked P (e i)).val : ℝ) * Ideal.absNorm J.val := by
  rw [← Nat.cast_mul, ← map_mul, ← A.gen, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp

end Seeds
end PositiveUnits
