module

public import PositiveUnits.MixTest
public import PositiveUnits.Screen

/-!
# Inverse Fourier transform of the mixed lower test

After multiplication by the input weight, every inverse Gaussian is
again a Gaussian with a different local multiplier at each place.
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

def halfWeight (c : index F → ℝ) (x : Vec (index F)) :=
  gauss (fun i => c i / 2) x

def profile (k : Pick F 15) (v : InfinitePlace F) := coeff (one v) (k v)
def adjusted (c : index F → ℝ) (k : Pick F 15) (i : index F) :=
  placeWeights F (profile k) i * (128 * c i)

def cross (c : index F → ℝ) (x : Vec (index F)) : ℝ :=
  ∑ k : Pick F 15, law k * gauss (adjusted c k) x

theorem cross_nn (c : index F → ℝ) (x : Vec (index F)) : 0 ≤ cross c x :=
  sum_nonneg fun k _ => mul_nonneg (law_pos k).le (gauss_pos _ _).le

theorem halfWeight_sq (c : index F → ℝ) (x : Vec (index F)) :
    halfWeight c x ^ 2 = gauss c x := by
  simp only [sq,halfWeight,gauss,← exp_add,energy,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  ring

theorem mixed_gauss {c : index F → ℝ} (k : Pick F 15) (x : Vec (index F)) :
    halfWeight c x * gauss (fun i => tuned c k i / (1/128)) x = gauss (adjusted c k) x := by
  simp only [halfWeight,gauss,← exp_add,energy]
  apply congrArg Real.exp
  rw [← neg_add,← mul_add,← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [adjusted,at_place,profile,coeff,tuned,scales,div_eq_mul_inv]
  ring

theorem clipped_point {c : index F → ℝ} (hc : ∀ i, 0 < c i) (x : Vec (index F))
    (d : ℕ) (hx : halfWeight c x < exp (-(d:ℝ))) :
    cross c x ≤ Independent.discount d * halfWeight c x := by
  have hd : -(energy (fun j => c j/2) x) < -(d:ℝ) := exp_lt_exp.mp hx
  have hw : 0 ≤ halfWeight c x := (gauss_pos _ _).le
  rw [cross,← one_mul (Independent.discount d * _),← law_total F,Finset.sum_mul]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (law_pos k).le
  rw [← mixed_gauss,mul_comm (halfWeight c x)]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [gauss,Independent.discount,exp_le_exp]
  have he : energy (fun j => c j/2) x ≤
      8 * energy (fun i => tuned c k i / (1/128)) x := by
    rw [energy,energy,mul_left_comm (8:ℝ)]
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [tuned,at_place,scales]
    have hr := rate_max (one (whereAt i)) (k (whereAt i))
    have hp := rate_pos (one (whereAt i)) (k (whereAt i))
    field_simp
    nlinarith [hc i]
  linarith [Nat.cast_nonneg (α := ℝ) d]

variable {α : Type*} [Fintype α]

theorem mixed_wave {c : index F → ℝ} (hc : ∀ i, 0 < c i)
    (y : α → Vec (index F)) :
    let w := fun j => halfWeight c (y j)
    Integrable (fun ξ => mixTest c 15 ξ * (wave y w ξ).re) ∧
    (∫ ξ, mixTest c 15 ξ * (wave y w ξ).re) =
      (mass c (1/128) * factorM F 15) * ∑ j, cross c (y j) := by
  let w := fun j => halfWeight c (y j)
  have he (ξ : Vec (index F)) : mixTest c 15 ξ * (wave y w ξ).re =
      ∑ k : Pick F 15, ampAll k * (test (tuned c k) (1/128) ξ * (wave y w ξ).re) := by
    rw [expand_test,Finset.sum_mul]
    simp only [mul_assoc]
  have hh (k : Pick F 15) := test_wave (tuned_pos hc k) (by norm_num : (0:ℝ) < 1/128) y w
  have hi (k : Pick F 15) := (hh k).1.const_mul (ampAll k)
  change Integrable (fun ξ => mixTest c 15 ξ * (wave y w ξ).re) ∧
    (∫ ξ, mixTest c 15 ξ * (wave y w ξ).re) = _
  simp only [he]
  refine ⟨integrable_finsetSum _ (fun k _ => hi k),?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [cross,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,(hh k).2,← mul_assoc,tuned_mass hc,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show w j = halfWeight c (y j) from rfl, mixed_gauss,law_eq]
  have := factorM_pos F 15
  field_simp

end PositiveUnits.Mix
