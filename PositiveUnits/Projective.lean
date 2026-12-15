module

public import PositiveUnits.LocalHeight
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Tactic.Linarith

/-!
# The ideal and archimedean parts of a height

These estimates keep the common ideal in the calculation. This matters
when a single class representative is used for many lattice points.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace Height Finset Real
open scoped Classical

namespace PositiveUnits.Independent

variable {F : Type} [Field F]

def pairIdeal (a b : 𝓞 F) : Ideal (𝓞 F) := Ideal.span (Set.range ![a,b])

theorem left_mem (a b : 𝓞 F) : a ∈ pairIdeal a b := Ideal.subset_span ⟨0,rfl⟩

theorem right_mem (a b : 𝓞 F) : b ∈ pairIdeal a b := Ideal.subset_span ⟨1,rfl⟩

theorem pair_le {a b : 𝓞 F} {I : Ideal (𝓞 F)} (ha : a ∈ I) (hb : b ∈ I) :
    pairIdeal a b ≤ I := by
  rw [pairIdeal,Ideal.span_le,Set.range_subset_iff,Fin.forall_fin_two]
  exact ⟨ha,hb⟩

theorem pair_ne (a : 𝓞 F) {b : 𝓞 F} (hb : b ≠ 0) : pairIdeal a b ≠ 0 := by
  intro he
  have h := right_mem a b
  rw [he] at h
  exact hb h

variable [NumberField F]

def placeVolume (M : InfinitePlace F → ℝ) := ∏ v, M v ^ v.mult

theorem volume_const (F : Type) [Field F] [NumberField F] (c : ℝ) :
    placeVolume (fun _ : InfinitePlace F => c) = c ^ Module.finrank ℚ F := by
  rw [placeVolume, prod_pow_eq_pow_sum, sum_mult_eq]

theorem volume_scale (M : InfinitePlace F → ℝ) (c : ℝ) :
    placeVolume (fun v => c * M v) = c ^ Module.finrank ℚ F * placeVolume M := by
  rw [← volume_const F c]
  simp only [placeVolume, mul_pow, prod_mul_distrib]

theorem volume_pow (M : InfinitePlace F → ℝ) (n : ℕ) :
    placeVolume (fun v => M v ^ n) = placeVolume M ^ n := by
  unfold placeVolume
  rw [← prod_pow]
  exact prod_congr rfl fun v _ => by rw [← pow_mul, ← pow_mul,mul_comm]

theorem volume_mono {M N : InfinitePlace F → ℝ} (hm : ∀ v, 0 ≤ M v) (h : ∀ v, M v ≤ N v) :
    placeVolume M ≤ placeVolume N :=
  prod_le_prod₀ (fun v _ => pow_nonneg (hm v) _) fun v _ => pow_le_pow_left₀ (hm v) (h v) _

theorem arch_norm (a : 𝓞 F) :
    placeVolume (fun v : InfinitePlace F => v (a:F)) = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [placeVolume, prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp

theorem ideal_le_volume {a : 𝓞 F} {I : Ideal (𝓞 F)} (ha : a ∈ I) (hn : a ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ placeVolume (fun v : InfinitePlace F => v (a:F)) := by
  rw [arch_norm]
  exact Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hn)))
    (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)))

theorem pair_height (a : 𝓞 F) {b : 𝓞 F} (hb : b ≠ 0) :
    mulHeight₁ ((a:F)/b) * (Ideal.absNorm (pairIdeal a b) : ℝ) =
      placeVolume (fun v : InfinitePlace F => max (v (a:F)) (v (b:F))) := by
  let x : Fin 2 → 𝓞 F := ![a,b]
  have hx : x ≠ 0 := fun h => hb (congrFun h 1)
  have hX : (fun i => (x i:F)) ≠ 0 :=
    fun h => hb (RingOfIntegers.coe_injective ((congrFun h 1).trans (map_zero _).symm))
  have hx' : ![(a:F),(b:F)] = (fun i => (x i:F)) := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩
  have hm (v : InfinitePlace F) :
      (⨆ i, v (x i : F)) = max (v (a:F)) (v (b:F)) := by
    apply eq_of_forall_ge_iff
    intro y
    rw [ciSup_le_iff (Finite.bddAbove_range _), Fin.forall_fin_two, max_le_iff]
    rfl
  have hn := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  rw [mulHeight₁_div_eq_mulHeight,hx', NumberField.mulHeight_eq hX, mul_assoc,
    mul_comm _ (Ideal.absNorm (pairIdeal a b) : ℝ)]
  change _ * ((Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) * _) = _
  rw [hn, mul_one]
  simp only [hm, placeVolume]

/-- The common factor I may be arbitrarily large. -/
theorem pair_height_le {a b : 𝓞 F} {I : Ideal (𝓞 F)} (ha : a ∈ I)
    (hb : b ∈ I) (hn : b ≠ 0) {M : InfinitePlace F → ℝ}
    (hu : ∀ v, v (a:F) ≤ M v) (hv : ∀ v, v (b:F) ≤ M v) :
    mulHeight₁ ((a:F)/b) * (Ideal.absNorm I : ℝ) ≤ placeVolume M := by
  have hp : Ideal.absNorm (pairIdeal a b) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (pair_ne a hn)
  have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hp)
    (Ideal.absNorm_dvd_absNorm_of_le (pair_le ha hb))
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (mulHeight₁_nonneg ((a:F)/b))).trans ?_
  rw [pair_height a hn]
  exact volume_mono (fun v => le_max_of_le_left (apply_nonneg v _))
    fun v => max_le (hu _) (hv _)

theorem cross_arch (q : ℕ) (a b : 𝓞 F) (hb : b ≠ 0) :
    (Ideal.absNorm (Ideal.span {cross q a b}) : ℝ) ≤
      2 ^ Module.finrank ℚ F *
        (mulHeight₁ ((a:F)/b) * (Ideal.absNorm (pairIdeal a b) : ℝ))^(q+1) := by
  rw [← arch_norm, pair_height a hb, ← volume_pow, ← volume_scale]
  refine volume_mono (fun v => apply_nonneg v _) fun v => ?_
  let A := v (a:F)
  let B := v (b:F)
  have ha : 0 ≤ A := apply_nonneg _ _
  have hb : 0 ≤ B := apply_nonneg _ _
  have h₁ : A^q*B ≤ max A B^(q+1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ ha (le_max_left _ _) _) (le_max_right _ _) hb
      (pow_nonneg (le_max_of_le_left ha) _)
  have h₂ : B^q*A ≤ max A B^(q+1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hb (le_max_right _ _) _) (le_max_left _ _) ha
      (pow_nonneg (le_max_of_le_right hb) _)
  change v (algebraMap (𝓞 F) F (a^q*b-b^q*a)) ≤ _
  rw [map_sub,map_mul,map_mul,map_pow,map_pow]
  refine (v.val.sub_le_add _ _).trans ?_
  simp only [map_mul,map_pow]
  rw [two_mul]
  exact add_le_add h₁ h₂

end PositiveUnits.Independent
