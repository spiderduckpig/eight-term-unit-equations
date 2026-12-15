module

public import PositiveUnits.GoodWave
public import PositiveUnits.MomentBound

/-!
# The Fourier comparison with dependent tuples excluded

The error is paid partly by the first moment at half the input scale,
partly by a polynomial term. This leaves the exponential moment loss
unchanged. The factor four is independent of the degree.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Real MeasureTheory Finset
open scoped Real Classical

namespace PositiveUnits.Independent
open Moment

private theorem pay {δ V E : ℝ} (hd : 0 < δ) (hv : 0 ≤ V) (he : 0 ≤ E) :
    E * V^7 ≤ (δ*V + E/δ^7)^8 := by
  let s := δ*V + E/δ^7
  have h₁ : E ≤ s*δ^7 := (div_le_iff₀ (by positivity)).mp (le_add_of_nonneg_left (by positivity))
  have h₂ : δ*V ≤ s := le_add_of_nonneg_right (by positivity)
  have hs : 0 ≤ s := (mul_nonneg hd.le hv).trans h₂
  calc
    _ ≤ s * δ^7 * V^7 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = s * (δ*V)^7 := by ring
    _ ≤ s * s^7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) hs
    _ = _ := (pow_succ' s 7).symm

private theorem add_eighth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^8+b^8 ≤ (a+b)^8 := by
  rw [← sub_nonneg]
  ring_nf
  positivity

private theorem after_loss {z u : ℂ} {L : ℝ} (hl : 0 ≤ L) (h : ‖z‖^8 ≤ ‖u‖ + L^8) :
    (max (z.re - L) 0)^16 ≤ ‖u‖^2 := by
  rcases le_total z.re L with h₁|h₁
  · rw [max_eq_right (sub_nonpos.mpr h₁), zero_pow (by decide)]
    positivity
  have hp := sub_nonneg.mpr h₁
  have he := add_eighth hp hl
  rw [sub_add_cancel] at he
  have hh := (he.trans (pow_le_pow_left₀ (hl.trans h₁) (Complex.re_le_norm z) 8)).trans h
  rw [max_eq_left hp, show (16:ℕ) = 8*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (le_of_add_le_add_right hh) _

variable {ι α : Type*} [Fintype ι] [Fintype α]
    {L : Submodule ℤ (Vec ι)} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : ι → ℝ} {R : ℝ} {i : ι}

private theorem large_case {Z X B : ℝ} (hz : 0 < Z) (hx : 2*X < Z)
    (hc : ∀ j, 0 < c j)
    (h : (mass c 2 * (Z-X))^16 ≤
      mass c (1/128) * (B * Z^8) * mass c (4095/1920)^15) (hb : 0 ≤ B) :
    Z^8 ≤ 4^8 * inflation (Fintype.card ι)^8 * B := by
  have hm := mass_pos hc (by norm_num : (0:ℝ) < 2)
  apply le_of_mul_le_mul_left _ (show 0 < mass c 2^16 * Z^8 / 2^16 by positivity)
  calc
    _ = (mass c 2 * (Z/2))^16 := by ring
    _ ≤ (mass c 2 * (Z-X))^16 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hm.le) _
    _ ≤ _ := h
    _ = mass c (1/128) * mass c (4095/1920)^15 * (B * Z^8) := by ring
    _ = mass c 2^16 * K^(Fintype.card ι) * (B * Z^8) := by rw [masses hc]
    _ ≤ mass c 2^16 * inflation (Fintype.card ι)^8 * (B * Z^8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (K_pow _) (by positivity))
        (by positivity)
    _ = _ := by ring

theorem alternative (hc : ∀ j, 0 < c j) (hx : Eligible (fun a => (x a).val i) r)
    {D : ℕ} (hD : 0 < D) (hsep : ∀ p : Fin 8 → α, Both (fun j => (x (p j)).val i) D)
    (hn : ¬ManyFull r (R^8)) {δ : ℝ} (hδ : 0 < δ) :
    let Z := ∑ a, gauss c (x a).val
    let V := ∑ a, gauss (fun j => c j / 2) (x a).val
    Z ≤ 2*(δ*V + loss D / δ^7) ∨
      Z^8 ≤ (4*(R*inflation (Fintype.card ι)))^8 * theta L (fun j => 128*c j) := by
  let a := fun j => (x j).val i
  let y := fun j => (x j).val
  let w := fun j => gauss (fun k => c k / 2) (y j)
  let Z := ∑ j, gauss c (y j)
  let V := ∑ j, w j
  let X := δ*V + loss D / δ^7
  let θ := theta L (fun j => 128*c j)
  have hw (j) : 0 ≤ w j := (gauss_pos _ _).le
  have hw' (j) : w j ≤ 1 := by
    apply exp_le_one_iff.mpr
    have hp : 0 ≤ energy (fun k => c k/2) (y j) :=
      mul_nonneg pi_pos.le (sum_nonneg fun k _ =>
        mul_nonneg (div_nonneg (hc k).le (by norm_num)) (sq_nonneg _))
    exact neg_nonpos.mpr hp
  have hv : 0 ≤ V := sum_nonneg fun j _ => hw j
  have hd : 0 ≤ loss D := by unfold loss; positivity
  have hl : 0 ≤ X := by unfold X; positivity
  have hθ : 0 ≤ θ := tsum_nonneg fun _ => (gauss_pos _ _).le
  rcases le_or_gt Z (2*X) with he|he
  · exact Or.inl he
  right
  have hz : 0 < Z := by linarith
  have hs (j) : w j * w j = gauss c (y j) := by
    simp only [w, gauss, ← exp_add, energy, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    ring
  let U := mainWave a y w
  let f := fun ξ => (wave y w ξ).re - X
  have hfg (ξ) : (max (f ξ) 0)^16 ≤ ‖U ξ‖^2 :=
    after_loss hl ((wave_error hD hx.1 hx.2.1 hsep y w hw hw' ξ).trans
      (add_le_add le_rfl (pay hδ hv hd)))
  obtain ⟨hi,hi'⟩ := test_wave hc (by norm_num : (0:ℝ) < 2) y w
  obtain ⟨ht,ht'⟩ := test_integral hc (by norm_num : (0:ℝ) < 2)
  have hm := mass_pos hc (by norm_num : (0:ℝ) < 2)
  have hi₁ : Integrable (fun ξ => test c 2 ξ * f ξ) := by
    simp only [f,mul_sub]
    exact hi.sub (ht.mul_const X)
  have hz₁ : (∫ ξ, test c 2 ξ * f ξ) = mass c 2 * (Z-X) := by
    simp only [f,mul_sub]
    rw [integral_sub hi (ht.mul_const X), hi',integral_mul_const,ht']
    have hsum : ∑ j, w j * gauss (fun k => c k/2) (y j) = Z :=
      sum_congr rfl fun j _ => hs j
    rw [hsum]
  obtain ⟨hj,hj'⟩ := good_upper hc hx hn w
  have hw₂ : (∑ j, w j ^ 2) = Z := sum_congr rfl fun j _ => by rw [sq,hs]
  rw [hw₂] at hj'
  have h := test_lower_le hc f (fun ξ => ‖U ξ‖^2) hfg hi₁ hj
    (by rw [hz₁]; exact mul_nonneg hm.le (by linarith))
  rw [hz₁] at h
  have hu := mass_pos hc (by norm_num : (0:ℝ) < 4095/1920)
  have h' := large_case (B := R^8 * θ) hz he hc
    (h.trans (mul_le_mul_of_nonneg_right hj' (pow_pos hu 15).le)) (by positivity)
  exact h'.trans_eq (by unfold θ; ring)

end PositiveUnits.Independent
