module

public import PositiveUnits.Projective

/-!
# A uniform height gap for the fields in the mixed tower

The primes of norm 2401 alone pay enough in the Frobenius congruence
to leave a strict surplus over the archimedean loss at every degree.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Height Finset Real
open scoped Classical nonZeroDivisors

namespace PositiveUnits.Independent

def HeightGap (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (φ : F →+* ℝ) (x : F), 0 < φ x → φ x ≠ 1 →
    (Module.finrank ℚ F:ℝ)/5000 ≤ logHeight₁ x

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem cross_ne {q : ℕ} (hq : 1 < q)
    (φ : F →+* ℝ) (a b : 𝓞 F) (hb : b ≠ 0)
    (hy : 0 < φ ((a:F)/b)) (hne : φ ((a:F)/b) ≠ 1) : cross q a b ≠ 0 := by
  intro h
  have h' : (a:F)^q * b = (b:F)^q * a := by
    apply_fun algebraMap (𝓞 F) F at h
    rw [cross, map_sub, map_mul, map_mul, map_pow, map_pow, map_zero, sub_eq_zero] at h
    exact h
  have hh : ((a:F)/b)^q = (a:F)/b := by
    have hb' : (b:F) ≠ 0 := by exact_mod_cast hb
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ hb') hb', h',mul_comm]
  have he := congrArg φ hh
  rw [map_pow] at he
  have hl := congrArg Real.log he
  rw [log_pow] at hl
  have hl0 : log (φ ((a:F)/b)) = 0 :=
    (mul_eq_zero.mp (show ((q:ℝ)-1)*log (φ ((a:F)/b)) = 0 by linarith only [hl])).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hq)))
  exact hne (Real.log_injOn_pos hy zero_lt_one (hl0.trans Real.log_one.symm))

private theorem norm_lower {α : Type} [Fintype α]
    (f : α → Ideal (𝓞 F)) (hi : Function.Injective f) (hp : ∀ i, (f i).IsMaximal)
    (hq : ∀ i, Ideal.absNorm (f i) = 2401)
    (hd : Module.finrank ℚ F ≤ 4 * Fintype.card α)
    (a b : 𝓞 F) (hb : b ≠ 0) (hn : cross 2401 a b ≠ 0) :
    (Ideal.absNorm (pairIdeal a b) : ℝ)^2402 * 7 ^ Module.finrank ℚ F ≤
      (Ideal.absNorm (Ideal.span {cross 2401 a b}) : ℝ) := by
  have hf (i : α) (t : 𝓞 F) : t^2401-t ∈ f i := by
    rw [← hq i]
    exact residue_fixed (hp _) (by rw [hq]; decide) t
  have he := cross_divisible f hi hp hf (left_mem a b) (right_mem a b) (pair_ne a hb)
  have hn' : Ideal.absNorm (Ideal.span {cross 2401 a b}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hn)
  have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') (map_dvd Ideal.absNorm he)
  rw [map_mul,map_prod,map_pow] at hh
  simp only [hq,prod_const,card_univ] at hh
  have h7 : 7 ^ Module.finrank ℚ F ≤ 2401 ^ Fintype.card α := by
    rw [show 2401 = 7^4 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hd
  have he := Nat.cast_le (α := ℝ) |>.mpr ((Nat.mul_le_mul_left _ h7).trans hh)
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using he

private theorem height_numerics {d : ℕ} {H : ℝ} (hp : 0 < H)
    (h : (7:ℝ)^d ≤ 2^d * H^2402) : (d:ℝ)/5000 ≤ log H := by
  have he := Real.log_le_log (by positivity : (0:ℝ) < 7^d) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at he
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/7)
  rw [log_div (by norm_num) (by norm_num)] at hl
  push_cast at he
  linarith only [he, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d),
    Nat.cast_nonneg (α := ℝ) d]

/-- A quarter of a prime of norm 7⁴ per degree forces a fixed positive
absolute logarithmic height for each positive element other than 1. -/
theorem height_gap {α : Type} [Fintype α]
    (f : α → Ideal (𝓞 F)) (hi : Function.Injective f) (hp : ∀ i, (f i).IsMaximal)
    (hq : ∀ i, Ideal.absNorm (f i) = 2401)
    (hd : Module.finrank ℚ F ≤ 4 * Fintype.card α) : HeightGap F := by
  intro φ x hx hn
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hc := cross_ne (by decide : 1 < 2401) φ a b hb' hx hn
  have hh := (norm_lower f hi hp hq hd a b hb' hc).trans (cross_arch _ a b hb')
  have hd' : 0 < (Ideal.absNorm (pairIdeal a b) : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (pair_ne a hb')))
  apply height_numerics (mulHeight₁_pos _)
  apply le_of_mul_le_mul_left _ (pow_pos hd' 2402)
  rw [mul_pow, ← mul_assoc, mul_comm _ ((Ideal.absNorm (pairIdeal a b) : ℝ) ^ (2401+1))] at hh
  exact hh

end PositiveUnits.Independent
