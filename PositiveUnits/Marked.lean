module

public import UnitDistance.RelativeUnits
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# A common group for generators of marked ideals

Raise all the ideals to the class number before taking generators. One
logarithm per marked prime and one per fundamental unit then suffice, after
division by the class number. No independence of this list is assumed.
-/

@[expose] public section
noncomputable section
open NumberField NumberField.Units IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
namespace PositiveUnits
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev NZ (F : Type) [Field F] := (Ideal (𝓞 F))⁰
abbrev Place (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S]
variable (P : S → Place F)

def marked (e : S → ℕ) : NZ F :=
  ⟨∏ i, (P i).asIdeal ^ e i, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (P i).ne_bot)⟩

/- Adapt the valuation argument in UnitDistance.RelativeIdealCosetsDistinct. -/
omit [Fintype S] in
private theorem fac_pow (e : S → ℕ) (T : Finset S) :
    factorization (∏ i ∈ T, (P i).asIdeal ^ e i) =
      ∑ i ∈ T, e i • factorization (P i).asIdeal := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, factorization_one]
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, factorization_mul
      (pow_ne_zero _ (P i).ne_bot)
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (P j).ne_bot),
      factorization_pow, ih]

theorem marked_injective (hp : Function.Injective P) : Function.Injective (marked P) := by
  have count (e : S → ℕ) (i : S) :
      factorization (marked P e).val (P i).asIdeal = e i := by
    have h (j : S) : factorization (P j).asIdeal (P i).asIdeal =
        if i = j then 1 else 0 := by
      rw [factorization_eq_count, normalizedFactors_irreducible (P j).irreducible,
        normalize_eq, Multiset.count_singleton]
      have he : (P i).asIdeal = (P j).asIdeal ↔ i = j :=
        ⟨fun he => hp (HeightOneSpectrum.ext he), by rintro rfl; rfl⟩
      simp [he]
    simp [marked, fac_pow, h]
  intro e f h
  funext i
  rw [← count e, h, count]

theorem generator_of_class {J : NZ F} (h : ClassGroup.mk0 J = 1) :
    ∃ x : 𝓞 F, x ≠ 0 ∧ Ideal.span {x} = J.val := by
  have : Submodule.IsPrincipal J.val := (ClassGroup.mk0_eq_one_iff J.property).mp h
  let x := Submodule.IsPrincipal.generator J.val
  have hx : Ideal.span {x} = J.val := Ideal.span_singleton_generator _
  refine ⟨x, ?_, hx⟩
  intro hz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp J.property) (by rw [← hx, hz]; simp)

theorem power_generator (I : Ideal (𝓞 F)) (hi : I ≠ 0) :
    ∃ x : 𝓞 F, x ≠ 0 ∧ Ideal.span {x} = I ^ classNumber F := by
  let J : NZ F := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
  exact generator_of_class (J := J ^ classNumber F) (by
    rw [map_pow]
    exact pow_card_eq_one)

def unitProd (F : Type) [Field F] [NumberField F] (n : Fin (rank F) → ℤ) : (𝓞 F)ˣ :=
  ∏ i, fundSystem F i ^ n i

theorem unitProd_eq_sign {m n : Fin (rank F) → ℤ}
    (h : unitProd F m = unitProd F n ∨ unitProd F m = -unitProd F n) : m = n := by
  have h1 := fun_eq_repr F (x := unitProd F m) (f := m)
    (Subgroup.one_mem _) (by rw [one_mul]; rfl)
  rw [h1]
  symm
  rcases h with h | h
  · exact fun_eq_repr F (Subgroup.one_mem _) (by rw [h, one_mul]; rfl)
  · exact fun_eq_repr F neg_one_mem_torsion (by rw [h, neg_one_mul]; rfl)

variable (φ : F →+* ℝ)

def value (a : 𝓞 F) : ℝ := φ (a : F)

omit [NumberField F] in
theorem value_ne {a : 𝓞 F} (h : a ≠ 0) : value φ a ≠ 0 := by
  exact (map_ne_zero_iff φ φ.injective).mpr (RingOfIntegers.coe_injective.ne h)

private theorem unit_logs (u : (𝓞 F)ˣ) :
    ∃ n : Fin (rank F) → ℤ,
    Real.log (value φ u.val) =
      ∑ i, (n i : ℝ) * Real.log (value φ (fundSystem F i).val) := by
  obtain ⟨⟨ζ, n⟩, hu, _⟩ := exist_unique_eq_mul_prod F u
  have hz : Real.log (value φ ζ.val.val) = 0 := by
    rcases UnitDistance.RelativeUnits.torsion_eq_one_or_neg_one φ ζ.val ζ.property with h|h <;>
      simp [h, value]
  let f : (𝓞 F)ˣ →* ℝ := (φ.toMonoidHom.comp
    (algebraMap (𝓞 F) F).toMonoidHom).comp (Units.coeHom _)
  have hf (a : (𝓞 F)ˣ) : f a ≠ 0 := value_ne φ a.ne_zero
  refine ⟨n, ?_⟩
  change Real.log (f u) = ∑ i, (n i : ℝ) * Real.log (f (fundSystem F i))
  change Real.log (f ζ.val) = 0 at hz
  rw [hu, map_mul, Real.log_mul (hf _) (hf _), hz, zero_add, map_prod,
    Real.log_prod (fun _ _ => hf _)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zpow, Real.log_zpow]

/-- An explicit translate for the logarithms of *all* generators, including
all unit multiples. The translating ideal need not be principal. -/
theorem log_cover (J : NZ F) :
    ∃ (s : Finset ℝ) (z : ℝ), s.card ≤ rank F + Fintype.card S ∧
      ∀ (e : S → ℕ) (a : 𝓞 F), a ≠ 0 → Ideal.span {a} = (marked P e).val * J.val →
        Real.log (value φ a) - z ∈ Submodule.span ℤ (s : Set ℝ) := by
  obtain ⟨b, hb, hJ⟩ := power_generator J.val (mem_nonZeroDivisors_iff_ne_zero.mp J.property)
  choose g hg hgP using fun i => power_generator (P i).asIdeal (P i).ne_bot
  let H : ℝ := classNumber F
  have hH : H ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero F)
  let t := fun i => Real.log (value φ (fundSystem F i).val) / H
  let p := fun i => Real.log (value φ (g i)) / H
  let s := Finset.univ.image t ∪ Finset.univ.image p
  refine ⟨s, Real.log (value φ b) / H, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  intro e a ha h
  let d := (∏ i, g i ^ e i) * b
  have hd : d ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hg i)) hb
  have he : Ideal.span {d} = Ideal.span {a ^ classNumber F} := by
    rw [← Ideal.span_singleton_pow, h, mul_pow]
    unfold d
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.prod_span_singleton, hJ]
    change _ = (∏ i, (P i).asIdeal ^ e i) ^ classNumber F * _
    rw [← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [← Ideal.span_singleton_pow, hgP, pow_right_comm]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  obtain ⟨n, hn⟩ := unit_logs φ u
  let f := φ.comp (algebraMap (𝓞 F) F)
  have hf (x : 𝓞 F) (hx : x ≠ 0) : f x ≠ 0 := value_ne φ hx
  have hlog := congrArg (fun x => Real.log (f x)) hu
  rw [map_mul, Real.log_mul (hf _ hd) (hf _ u.ne_zero), map_pow, Real.log_pow] at hlog
  have hdlog : Real.log (f d) =
      (∑ i, (e i : ℝ) * Real.log (f (g i))) + Real.log (f b) := by
    unfold d
    rw [map_mul, Real.log_mul (hf _ (Finset.prod_ne_zero_iff.mpr
      fun i _ => pow_ne_zero _ (hg i))) (hf _ hb), map_prod,
      Real.log_prod (fun i _ => hf _ (pow_ne_zero _ (hg i)))]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by rw [map_pow, Real.log_pow])
  change Real.log (f u.val) = ∑ i, (n i : ℝ) * Real.log (f (fundSystem F i).val) at hn
  rw [hdlog, hn] at hlog
  have heq : Real.log (value φ a) - Real.log (value φ b) / H =
      (∑ i, n i • t i) + ∑ i, (e i : ℤ) • p i := by
    change Real.log (f a) - Real.log (f b) / H =
      (∑ i, n i • (Real.log (f (fundSystem F i).val) / H)) +
        ∑ i, (e i : ℤ) • (Real.log (f (g i)) / H)
    simp only [zsmul_eq_mul, Int.cast_natCast, ← mul_div_assoc, ← Finset.sum_div]
    field_simp
    change _ = H * Real.log (f a) at hlog
    linarith
  rw [heq]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))))
    (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))))

end PositiveUnits
