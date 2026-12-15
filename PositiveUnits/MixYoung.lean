module

public import PositiveUnits.MixTest
public import PositiveUnits.GoodWave

/-!
# The degree-sixteen lower bound with two local frequencies

The Young inequality is applied with a variable comparison function.
The mass of the original Gaussian is retained on both sides.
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

open Moment
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private theorem young (x y : ℝ) :
    16*y^15*x ≤ x^16 + 15*y^16 := by
  have e : x^16 + 15*y^16 - 16*y^15*x =
      (x^8-y^8)^2 + 2*(y^4*(x^4-y^4))^2 +
      4*(y^6*(x^2-y^2))^2 + 8*(y^7*(x-y))^2 := by ring
  rw [← sub_nonneg,e]
  positivity

theorem moment_lower {c : index F → ℝ} (hc : ∀ i, 0 < c i)
    (f g : Vec (index F) → ℝ) (hfg : ∀ ξ, (max (f ξ) 0)^16 ≤ g ξ)
    (hi : Integrable fun ξ => mixTest c 15 ξ * f ξ)
    (hj : Integrable fun ξ => test c (1/128) ξ * g ξ)
    (hp : 0 ≤ ∫ ξ, mixTest c 15 ξ * f ξ) :
    (∫ ξ, mixTest c 15 ξ * f ξ)^16 ≤
      (∫ ξ, test c (1/128) ξ * g ξ) * (mass c (1/128) * factorM F 16)^15 := by
  let z := ∫ ξ, mixTest c 15 ξ * f ξ
  let M := mass c (1/128) * factorM F 16
  let a := z / M
  have hm : 0 < M := mul_pos (mass_pos hc (by norm_num)) (factorM_pos _ _)
  have ha : 0 ≤ a := div_nonneg hp hm.le
  obtain ⟨hk,he⟩ := mix_integral hc 16
  have hr (ξ) : 16*a^15 * (mixTest c 15 ξ * f ξ) ≤
      test c (1/128) ξ * g ξ + 15*a^16 * mixTest c 16 ξ := by
    have h := young (max (f ξ) 0) (a * V c ξ)
    have hv := V_pos c ξ
    have hp' := test_pos c (1/128) ξ
    have hh := mul_le_mul_of_nonneg_left (le_max_left (f ξ) 0)
      (by positivity : 0 ≤ 16 * (a*V c ξ)^15)
    have hu := mul_le_mul_of_nonneg_left
      (hh.trans (h.trans (add_le_add (hfg ξ) le_rfl))) hp'.le
    unfold mixTest
    linarith only [hu]
  have h := integral_mono (hi.const_mul (16*a^15)) (hj.add (hk.const_mul (15*a^16))) hr
  simp only [Pi.add_apply] at h
  rw [integral_add hj (hk.const_mul (15*a^16)), integral_const_mul,integral_const_mul,he] at h
  have hza : z = a*M := (div_mul_cancel₀ _ hm.ne').symm
  change 16*a^15*z ≤ _ + 15*a^16*M at h
  change z^16 ≤ _ * M^15
  rw [hza] at h ⊢
  have h' : a^16*M ≤ (∫ ξ, test c (1/128) ξ * g ξ) := by linarith only [h]
  exact (show (a*M)^16 = a^16*M*M^15 by ring).trans_le
    (mul_le_mul_of_nonneg_right h' (pow_nonneg hm.le _))

theorem weighted_bound {D M N B Y R θ W : ℝ} (hd : 0 < D) (hm : 0 < M)
    (hW : 0 < W) (ht : 0 ≤ θ) (hy : 0 < Y-W/4)
    (hprice : N^15 ≤ B^8 * M^16)
    (h : (D*M*Y)^16 ≤ D * (R^8 * θ * W^8) * (D*N)^15) :
    (Y-W/4)^8 ≤ (R*B)^8 * θ := by
  have he : (Y-W/4) * W ≤ Y^2 := by nlinarith [sq_nonneg (Y-W/2)]
  have hp := pow_le_pow_left₀ (mul_pos hy hW).le he 8
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hd hm) 16)
  apply le_of_mul_le_mul_right _ (pow_pos hW 8)
  calc
    _ = (D*M)^16 * ((Y-W/4)*W)^8 := by ring
    _ ≤ (D*M)^16 * (Y^2)^8 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (D*M*Y)^16 := by ring
    _ ≤ _ := h
    _ = (D^16 * R^8 * θ * W^8) * N^15 := by ring
    _ ≤ (D^16 * R^8 * θ * W^8) * (B^8 * M^16) :=
      mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by ring

end PositiveUnits.Mix
