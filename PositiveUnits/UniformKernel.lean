module

public import PositiveUnits.UniformWave
public import PositiveUnits.UniformLocal

/-!
# The normalized inverse kernel against any finite weights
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

namespace PositiveUnits.Uniform

open Moment
open Mix (one whereAt at_place sum_by_place)
open Physical (Blend)

variable {F : Type} [Field F] [NumberField F]

theorem mixed_gauss {c : index F → ℝ} (k : Pick F 15)
    (x : Vec (index F)) :
    gauss (fun i => tuned c k i / (1/128)) x = gauss (K.adjusted c k) x := by
  apply congrArg (fun a => gauss a x)
  funext i
  rw [Blend.adjusted,at_place,tuned,at_place]
  change c i / rate (one (whereAt i)) (k (whereAt i)) / (1/128) =
    1 / rate (one (whereAt i)) (k (whereAt i)) * (128*c i)
  have := rate_pos (one (whereAt i)) (k (whereAt i))
  field_simp

variable {α : Type*} [Fintype α]

theorem mixed_wave {c : index F → ℝ} (hc : ∀ i, 0 < c i)
    (y : α → Vec (index F)) (w : α → ℝ) :
    Integrable (fun ξ => mixTest c 15 ξ * (wave y w ξ).re) ∧
    (∫ ξ, mixTest c 15 ξ * (wave y w ξ).re) =
      (mass c (1/128) * factorM F 15) * ∑ j, w j * K.value c (y j) := by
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
  simp only [K.expand,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,(hh k).2,← mul_assoc,tuned_mass hc,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mixed_gauss k, show K.law k = law k from rfl, law_eq]
  have := factorM_pos F 15
  field_simp


end PositiveUnits.Uniform
