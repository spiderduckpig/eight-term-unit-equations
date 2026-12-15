module

public import PositiveUnits.PhysicalDual
public import PositiveUnits.MixScale

/-!
# Finite mixtures on the lattice

Each local weighted sum is evaluated on one real or complex place.
Products of two local mixtures can then be handled with the very same
change of variables as a single Gaussian at each place.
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

namespace PositiveUnits.Physical

open Moment
open Mix (Digit Pick one whereAt at_place sum_by_place)

structure Blend (ι : Type) where
  p : Bool → ι → ℝ
  z : Bool → ι → ℝ
  hp : ∀ b i, 0 < p b i
  hz : ∀ b i, 0 < z b i

variable {F : Type} [Field F] [NumberField F] {ι κ : Type}

def radial (c : index F → ℝ) (x : Vec (index F)) (v : InfinitePlace F) :=
  π * ∑ i : index F, if whereAt i = v then (128*c i)*x i ^ 2 else 0

theorem radial_nn {c : index F → ℝ} (hc : ∀ i, 0 < c i)
    (x : Vec (index F)) (v : InfinitePlace F) : 0 ≤ radial c x v := by
  refine mul_nonneg pi_pos.le (sum_nonneg fun i _ => ?_)
  have := hc i
  split <;> positivity

theorem radial_sum (c : index F → ℝ) (x : Vec (index F))
    (a : InfinitePlace F → ℝ) :
    ∑ v, a v * radial c x v =
      energy (fun i => a (whereAt i) * (128*c i)) x := by
  simp only [radial,energy,mul_left_comm (a _) π, ← Finset.mul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext v
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite,mul_assoc]

namespace Blend
variable (A : Blend ι) (B : Blend κ)

def times : Blend (ι × κ) where
  p b i := A.p b i.1 * B.p b i.2
  z b i := A.z b i.1 + B.z b i.2
  hp _ _ := mul_pos (A.hp _ _) (B.hp _ _)
  hz _ _ := add_pos (A.hz _ _) (B.hz _ _)

def law (k : InfinitePlace F → ι) := ∏ v, A.p (one v) (k v)
def profile (k : InfinitePlace F → ι) (v : InfinitePlace F) := A.z (one v) (k v)
def adjusted (c : index F → ℝ) (k : InfinitePlace F → ι) (i : index F) :=
  placeWeights F (A.profile k) i * (128 * c i)

omit [NumberField F] in
theorem profile_pos (k : InfinitePlace F → ι) (v : InfinitePlace F) : 0 < A.profile k v :=
  A.hz _ _

theorem law_pos (k : InfinitePlace F → ι) : 0 < A.law k := prod_pos fun _ _ => A.hp _ _

variable [Fintype ι] [Fintype κ]

def eval (b : Bool) (t : ℝ) := ∑ i, A.p b i * exp (-(A.z b i)*t)
def value (c : index F → ℝ) (x : Vec (index F)) := ∏ v, A.eval (one v) (radial c x v)

theorem eval_times (b : Bool) (t : ℝ) : (A.times B).eval b t = A.eval b t * B.eval b t := by
  simp only [eval,times,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show -(A.z b i + B.z b j) * t = -A.z b i * t + -B.z b j * t by ring,exp_add]
  ring

theorem value_times (c : index F → ℝ) (x : Vec (index F)) :
    (A.times B).value c x = A.value c x * B.value c x := by
  simp only [value, eval_times, Finset.prod_mul_distrib]

theorem value_pos [Nonempty ι] (c : index F → ℝ) (x : Vec (index F)) :
    0 < A.value c x := prod_pos fun v _ =>
  sum_pos (fun i _ => mul_pos (A.hp (one v) i) (exp_pos _)) univ_nonempty

theorem expand (c : index F → ℝ) (x : Vec (index F)) :
    A.value c x = ∑ k : InfinitePlace F → ι, A.law k * gauss (A.adjusted c k) x := by
  unfold value eval
  rw [Fintype.prod_sum (κ := fun _ : InfinitePlace F => ι)]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  have h := radial_sum c x (A.profile k)
  have he : A.adjusted c k = fun i => A.profile k (whereAt i) * (128*c i) := by
    funext i
    rw [adjusted,at_place]
  simp only [law,← exp_sum,neg_mul,Finset.sum_neg_distrib,gauss,he]
  rw [← h]
  rfl

end Blend

end PositiveUnits.Physical
