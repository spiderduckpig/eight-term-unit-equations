module

public import PositiveUnits.MixYoung
public import PositiveUnits.MixTransform

/-!
# A weighted comparison for good tuples

The square-root estimate for two different masses costs one quarter
of the original second moment. The remaining term has the same theta
upper bound as in the single-frequency calculation.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open NumberField NumberField.InfinitePlace DedekindResidue
open NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory Real Filter Topology Finset
open scoped Classical nonZeroDivisors ENNReal Real

namespace PositiveUnits.Mix

open Moment Independent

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

variable {F : Type} [Field F] [NumberField F] {α : Type*} [Fintype α]
    {L : Submodule ℤ (Vec (index F))} [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℕ} {x : α → L} {c : index F → ℝ} {R : ℝ} {i : index F}

theorem comparison (p : Profile F) (hc : ∀ j, 0 < c j)
    (hx : Eligible (fun a => (x a).val i) r)
    {D : ℕ} (hD : 0 < D) (hsep : ∀ p : Fin 8 → α, Both (fun j => (x (p j)).val i) D)
    (hn : ¬ManyFull r (R^8)) {δ : ℝ} (hδ : 0 < δ) :
    let Z := ∑ a, cross c (x a).val
    let W := ∑ a, gauss c (x a).val
    let S := ∑ a, halfWeight c (x a).val
    (max (Z - (δ*S + loss D / δ^7) - W/4) 0)^8 ≤
      (R*boost (Module.finrank ℚ F))^8 * theta L (fun j => 128*c j) := by
  let a := fun j => (x j).val i
  let y := fun j => (x j).val
  let w := fun j => halfWeight c (y j)
  let Z := ∑ j, cross c (y j)
  let W := ∑ j, gauss c (y j)
  let S := ∑ j, w j
  let X := δ*S + loss D / δ^7
  let θ := theta L (fun j => 128*c j)
  have hw (j) : 0 ≤ w j := (gauss_pos _ _).le
  have hw' (j) : w j ≤ 1 := by
    apply exp_le_one_iff.mpr
    have hp : 0 ≤ energy (fun k => c k/2) (y j) :=
      mul_nonneg pi_pos.le (sum_nonneg fun k _ =>
        mul_nonneg (div_nonneg (hc k).le (by norm_num)) (sq_nonneg _))
    exact neg_nonpos.mpr hp
  have hv : 0 ≤ S := sum_nonneg fun j _ => hw j
  have hd : 0 ≤ loss D := by unfold loss; positivity
  have hl : 0 ≤ X := by unfold X; positivity
  have hθ : 0 ≤ θ := tsum_nonneg fun _ => (gauss_pos _ _).le
  change (max (Z-X-W/4) 0)^8 ≤ _ * θ
  rcases le_or_gt (Z-X-W/4) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide)]
    positivity
  rw [max_eq_left h.le]
  have hW : 0 < W := by
    have ha : Nonempty α := by
      by_contra h₀
      have : IsEmpty α := not_nonempty_iff.mp h₀
      have hz : Z = 0 := Fintype.sum_empty _
      have hw : W = 0 := Fintype.sum_empty _
      linarith
    exact sum_pos (fun _ _ => gauss_pos _ _) univ_nonempty
  let U := mainWave a y w
  let f := fun ξ => (wave y w ξ).re - X
  have hfg (ξ) : (max (f ξ) 0)^16 ≤ ‖U ξ‖^2 :=
    after_loss hl ((wave_error hD hx.1 hx.2.1 hsep y w hw hw' ξ).trans
      (add_le_add le_rfl (pay hδ hv hd)))
  obtain ⟨hi,hi'⟩ := mixed_wave hc y
  obtain ⟨ht,ht'⟩ := mix_integral hc 15
  have hm := mass_pos hc (by norm_num : (0:ℝ) < 1/128)
  have hi₁ : Integrable (fun ξ => mixTest c 15 ξ * f ξ) := by
    simp only [f,mul_sub]
    exact hi.sub (ht.mul_const X)
  have hz₁ : (∫ ξ, mixTest c 15 ξ * f ξ) =
      mass c (1/128) * factorM F 15 * (Z-X) := by
    simp only [f,mul_sub]
    rw [integral_sub hi (ht.mul_const X), hi',integral_mul_const,ht']
  obtain ⟨hj,hj'⟩ := good_upper hc hx hn w
  have hw₂ : (∑ j, w j ^ 2) = W := sum_congr rfl fun j _ => halfWeight_sq _ _
  rw [hw₂] at hj'
  have h₀ := moment_lower hc f (fun ξ => ‖U ξ‖^2) hfg hi₁ hj
    (by rw [hz₁]; exact mul_nonneg (mul_pos hm (factorM_pos F _)).le (by linarith))
  rw [hz₁] at h₀
  exact weighted_bound hm (factorM_pos F 15) hW hθ h (boost_bound p)
    (h₀.trans (mul_le_mul_of_nonneg_right hj'
      (pow_pos (mul_pos hm (factorM_pos F 16)) 15).le))

end PositiveUnits.Mix
