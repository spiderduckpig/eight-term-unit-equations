module

public import PositiveUnits.Theta

/-!
# Gaussian Fourier tests in Euclidean space

Take the Fourier transform in the ambient real vector space. All frequencies
are integrated there. The calculation needs just finite sums and the ordinary
Gaussian transform, so no choice of fundamental domain in frequency space is
necessary.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Real MeasureTheory DedekindResidue
open scoped Real Classical FourierTransform RealInnerProductSpace ComplexConjugate

namespace PositiveUnits.Moment

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

variable {ι α : Type*} [Fintype ι]

def phase (x ξ : Vec ι) : ℂ := (Real.fourierChar (-⟪ξ,x⟫) : ℂ)

theorem phase_zero (ξ : Vec ι) : phase 0 ξ = 1 := by
  simp [phase]

theorem phase_add (x y ξ : Vec ι) :
    phase (x+y) ξ = phase x ξ * phase y ξ := by
  rw [phase, inner_add_right, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  rfl

theorem phase_sub (x y ξ : Vec ι) :
    phase (x-y) ξ = phase x ξ * conj (phase y ξ) := by
  rw [sub_eq_add_neg, phase_add]
  congr 1
  rw [phase, inner_neg_right, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem phase_sum {β : Type*} (s : Finset β) (x : β → Vec ι) (ξ : Vec ι) :
    phase (∑ i ∈ s, x i) ξ = ∏ i ∈ s, phase (x i) ξ := by
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

def test (c : ι → ℝ) (r : ℝ) (ξ : Vec ι) : ℝ := gauss (fun i => r/c i) ξ

def mass (c : ι → ℝ) (r : ℝ) := (√(∏ i, r/c i))⁻¹

theorem mass_pos {c : ι → ℝ} {r : ℝ} (hc : ∀ i, 0 < c i) (hr : 0 < r) :
    0 < mass c r := inv_pos.mpr (sqrt_pos.mpr
      (Finset.prod_pos fun i _ => div_pos hr (hc i)))

theorem test_pos (c : ι → ℝ) (r : ℝ) (ξ : Vec ι) : 0 < test c r ξ :=
  gauss_pos _ _

theorem test_exp (c : ι → ℝ) (r : ℝ) (ξ : Vec ι) :
    test c r ξ = exp (-r * energy (fun i => (c i)⁻¹) ξ) := by
  simp only [test, gauss, energy, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
  congr 1
  ring

private theorem weighted_coe (c : ι → ℝ) (y : Vec ι) :
    weightedGaussianCM c y = (gauss c y : ℂ) := by
  simp only [weightedGaussianCM, ContinuousMap.coe_mk, gauss, energy,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow, neg_mul]

theorem test_phase {c : ι → ℝ} {r : ℝ} (hc : ∀ i, 0 < c i) (hr : 0 < r) (x : Vec ι) :
    Integrable (fun ξ => test c r ξ * (phase x ξ).re) ∧
    (∫ ξ, test c r ξ * (phase x ξ).re) = mass c r * gauss (fun i => c i/r) x := by
  let f : Vec ι → ℂ := fun ξ => (test c r ξ : ℂ) * phase x ξ
  have h : (∫ ξ, f ξ) = ↑(mass c r * gauss (fun i => c i/r) x) := by
    have he := fourier_weightedGaussianCM (c := fun i => r/c i)
      (fun i => div_pos hr (hc i)) x
    rw [Real.fourier_eq, weighted_coe, Complex.real_smul] at he
    simp only [inv_div, Circle.smul_def, smul_eq_mul, weighted_coe] at he
    rw [Complex.ofReal_mul]
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards with ξ
    exact mul_comm _ _
  have hi : Integrable f := by
    by_contra hn
    rw [integral_undef hn] at h
    exact (Complex.ofReal_ne_zero.mpr (mul_pos (mass_pos hc hr) (gauss_pos _ _)).ne') h.symm
  have he : (∫ ξ, (f ξ).re) = (∫ ξ, f ξ).re := integral_re hi
  rw [h] at he
  have hir : Integrable (fun ξ => (f ξ).re) := hi.re
  constructor
  · simpa only [f, Complex.re_ofReal_mul] using hir
  · simpa only [f, Complex.re_ofReal_mul, Complex.ofReal_re] using he

theorem test_integral {c : ι → ℝ} {r : ℝ} (hc : ∀ i, 0 < c i) (hr : 0 < r) :
    Integrable (test c r) ∧ (∫ ξ, test c r ξ) = mass c r := by
  simpa [phase_zero, gauss, energy] using test_phase hc hr 0

variable [Fintype α]

def wave (x : α → Vec ι) (w : α → ℝ) (ξ : Vec ι) : ℂ :=
  ∑ j, (w j : ℂ) * phase (x j) ξ

theorem test_wave {c : ι → ℝ} {r : ℝ} (hc : ∀ i, 0 < c i) (hr : 0 < r)
    (x : α → Vec ι) (w : α → ℝ) :
    Integrable (fun ξ => test c r ξ * (wave x w ξ).re) ∧
    (∫ ξ, test c r ξ * (wave x w ξ).re) =
      mass c r * ∑ j, w j * gauss (fun i => c i/r) (x j) := by
  have he (ξ : Vec ι) : test c r ξ * (wave x w ξ).re =
      ∑ j, w j * (test c r ξ * (phase (x j) ξ).re) := by
    simp only [wave, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hi (j : α) (_ : j ∈ Finset.univ) :=
    (test_phase hc hr (x j)).1.const_mul (w j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (test_phase hc hr _).2, mul_left_comm]

end PositiveUnits.Moment
