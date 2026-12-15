module

public import UnitDistance.ConjugatePrimePairs
public import UnitDistance.RelativeIdealCosetsNorm
public import UnitDistance.PrimeNormCounts

/-!
# Counting primes that move in a quadratic extension

A prime that moves has relative residue degree one. At most two of
them can contract to each prime downstairs. This gives all the density
information needed in the argument, even when other primes are inert.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain
open UnitDistance.NumberFieldAnalysis UnitDistance.RelativeIdealCosets
open scoped Classical
namespace PositiveUnits

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]
local notation "Spec" E => HeightOneSpectrum (𝓞 E)

omit [NumberField F] [Algebra.IsQuadraticExtension F K] in
private theorem divisor {p : Spec F} (P : PrimeFiber F K p) :
    P.val.asIdeal ∣ Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal := by
  apply Ideal.dvd_iff_le.mpr
  rw [Ideal.map_le_iff_le_comap]
  exact (congrArg HeightOneSpectrum.asIdeal P.property).symm.le

/-- The only other possibility is the extended ideal itself. -/
theorem norm_options {p : Spec F} (P : PrimeFiber F K p) :
    Ideal.absNorm P.val.asIdeal = Ideal.absNorm p.asIdeal ∨
    (Ideal.absNorm P.val.asIdeal = Ideal.absNorm p.asIdeal ^ 2 ∧
      P.val.asIdeal = Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal) := by
  let := primeFiber_liesOver F K p P
  have hp := primeIdeal_absNorm_gt_one F p
  have aux := (Ideal.absNorm_pow_inertiaDeg p.asIdeal P.val.asIdeal).symm
  by_cases h : P.val.asIdeal.inertiaDeg (𝓞 F) = 1
  · exact Or.inl (aux.trans (by rw [h, pow_one]))
  right
  have hge : Ideal.absNorm p.asIdeal ^ 2 ≤ Ideal.absNorm P.val.asIdeal := by
    rw [aux]
    have := Ideal.inertiaDeg_pos P.val.asIdeal (𝓞 F)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨I,hI⟩ := divisor P
  have he := congrArg Ideal.absNorm hI
  rw [absNorm_extendedIdeal, map_mul] at he
  have hpos : 0 < Ideal.absNorm p.asIdeal ^ 2 := pow_pos (by omega) _
  have hle := Nat.le_of_dvd hpos (show Ideal.absNorm P.val.asIdeal ∣ Ideal.absNorm p.asIdeal ^ 2
    from ⟨I.absNorm,he⟩)
  have hN := le_antisymm hle hge
  have h1 : I.absNorm = 1 := by
    rw [hN] at he
    exact Nat.eq_of_mul_eq_mul_left hpos (he.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff] at h1
  have h1' : I = 1 := by rw [Ideal.one_eq_top]; exact h1
  rw [h1',mul_one] at hI
  exact ⟨hN,hI.symm⟩

variable (ι : K ≃ₐ[F] K)

theorem moved_norm {p : Spec F} (P : PrimeFiber F K p)
    (hm : conjugateIdeal ι P.val.asIdeal ≠ P.val.asIdeal) :
    Ideal.absNorm P.val.asIdeal = Ideal.absNorm p.asIdeal := by
  rcases norm_options P with h | ⟨_,h⟩
  · exact h
  · exfalso
    apply hm
    rw [h, conjugateIdeal_extended]

theorem split_count {q : ℕ}
    (hm : ∀ P : PrimeNormFiber K q, conjugateIdeal ι P.val.asIdeal ≠ P.val.asIdeal) :
    primeNormCount K q ≤ primeNormCount F q * 2 := by
  let := Fintype.ofFinite (PrimeNormFiber K q)
  let := Fintype.ofFinite (PrimeNormFiber F q)
  let f : PrimeNormFiber K q → (Σ p : PrimeNormFiber F q, PrimeFiber F K p.val) :=
    fun P =>
      let p := P.val.under (𝓞 F)
      let P' : PrimeFiber F K p := ⟨P.val,rfl⟩
      ⟨⟨p,(moved_norm ι P' (hm P)).symm.trans P.property⟩,P'⟩
  have hi : Function.Injective f := by
    intro P Q h
    exact Subtype.ext (congrArg (fun u : (Σ p : PrimeNormFiber F q,
      PrimeFiber F K p.val) => u.2.val) h)
  rw [primeNormCount, primeNormCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : PrimeNormFiber F q, 2 := Finset.sum_le_sum fun p _ => by
      simpa only [Algebra.IsQuadraticExtension.finrank_eq_two F K] using
        primeFiber_card_le F K p.val
    _ = _ := by simp

theorem normalized_split {q : ℕ}
    (hm : ∀ P : PrimeNormFiber K q, conjugateIdeal ι P.val.asIdeal ≠ P.val.asIdeal) :
    normalizedPrimeNormCount K q ≤ normalizedPrimeNormCount F q := by
  rw [normalizedPrimeNormCount,normalizedPrimeNormCount,
    ← Module.finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have h := Nat.cast_le (α := ℝ) |>.mpr (split_count ι hm)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]

end PositiveUnits
