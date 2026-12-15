module

public import PositiveUnits.MixMass
public import PositiveUnits.UniformMass

/-!
# Multiplying the four-frequency bound across the infinite places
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

abbrev Pick (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Digit n

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def factorM (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  ∏ v : InfinitePlace F, localMass n (one v)

def ampAll (k : Pick F n) := ∏ v, amp (k v)
def weightAll (k : Pick F n) := ∏ v, localWeight (one v) (k v)
def law (k : Pick F 15) := ∏ v, prob (one v) (k v)

theorem factorM_pos (F : Type) [Field F] [NumberField F] (n : ℕ) : 0 < factorM F n :=
  Finset.prod_pos fun _ _ => localMass_pos _ _

theorem law_pos (k : Pick F 15) : 0 < law k :=
  Finset.prod_pos fun _ _ => prob_pos _ _

theorem weight_total (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∑ k : Pick F n, weightAll k = factorM F n := by
  exact (Fintype.prod_sum (κ := fun _ : InfinitePlace F => Digit n)
    (fun v => localWeight (one v))).symm

theorem law_eq (k : Pick F 15) : law k = weightAll k / factorM F 15 := by
  simp only [law,prob,weightAll,factorM,Finset.prod_div_distrib]

theorem law_total (F : Type) [Field F] [NumberField F] : ∑ k : Pick F 15, law k = 1 := by
  simp only [law_eq,← Finset.sum_div,weight_total,div_self (factorM_pos _ _).ne']

def boost (d : ℕ) := exp (0.450277 * d)

theorem boost_pos (d : ℕ) : 0 < boost d := exp_pos _

theorem boost_bound (p : Profile F) :
    factorM F 16 ^ 15 ≤ boost (Module.finrank ℚ F) ^ 8 * factorM F 15 ^ 16 := by
  have ht : ∑ v : InfinitePlace F, price (one v) ≤ 0.450277 * deg F := by
    rw [sum_by_place]
    norm_num [price]
    linarith only [p.complex, deg_eq F, deg_pos F]
  have hh := Finset.prod_le_prod₀ (s := univ)
    (fun v _ => pow_nonneg (localMass_pos 16 (one (F := F) v)).le 15)
    (fun v _ => mass_ineq (one v))
  rw [Finset.prod_pow,Finset.prod_mul_distrib,← exp_sum,Finset.prod_pow,
    ← Finset.mul_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [boost,← Real.exp_nat_mul,Real.exp_le_exp]
  change _ ≤ _ * (0.450277 * deg F)
  push_cast
  linarith

def scales (k : Pick F n) (v : InfinitePlace F) := rate (one v) (k v)
def tuned (c : index F → ℝ) (k : Pick F n) (i : index F) := c i / placeWeights F (scales k) i

omit [NumberField F] in
theorem tuned_pos {c : index F → ℝ} (hc : ∀ i, 0 < c i) (k : Pick F n)
    (i : index F) : 0 < tuned c k i := by
  rw [tuned,at_place]
  exact div_pos (hc _) (rate_pos _ _)

omit [NumberField F] in
private theorem scale_mass (k : Pick F n) (v : InfinitePlace F) :
    amp (k v) / √(scales k v ^ mult v) = localWeight (one v) (k v) := by
  unfold localWeight scales
  by_cases h : IsReal v
  · simp [one,mult,h]
  · simp only [one, decide_eq_false h, mult,ite_eq_right h,Real.sqrt_sq (rate_pos _ _).le]
    rfl

theorem tuned_mass {c : index F → ℝ} (hc : ∀ i, 0 < c i) (k : Pick F n) :
    ampAll k * mass (tuned c k) (1/128) = mass c (1/128) * weightAll k := by
  have he (i : index F) : 1/128 / tuned c k i = (1/128 / c i) * placeWeights F (scales k) i := by
    rw [tuned,div_div_eq_mul_div,mul_div_right_comm]
  have hp : 0 ≤ ∏ i, 1/128 / c i :=
    Finset.prod_nonneg fun i _ => div_nonneg (by norm_num) (hc i).le
  rw [mass,mass]
  simp only [he,Finset.prod_mul_distrib,prod_placeWeights,Real.sqrt_mul hp]
  rw [Real.sqrt_prod _ (fun v _ => pow_nonneg (show 0 ≤ scales k v from (rate_pos _ _).le) (mult v))]
  simp only [mul_inv,ampAll,weightAll,← scale_mass k,Finset.prod_div_distrib]
  ring

end PositiveUnits.Uniform
