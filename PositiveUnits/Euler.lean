module

public import PositiveUnits.Mellin
public import PositiveUnits.Ratio
public import UnitDistance.PrimeNormCounts

/-!
# The finite-field inequality for the marked Euler factors

Truncate every exponent at the same integer N, sum over the full box,
then let N tend to infinity. The field stays fixed during this limit.
-/

@[expose] public section
noncomputable section
open NumberField NumberField.Units NumberField.InfinitePlace
open DedekindResidue UnitDistance.NumberFieldAnalysis Filter Topology
open scoped Classical nonZeroDivisors Real
namespace PositiveUnits
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {S : Type} [Fintype S] (P : S → Place F)

def cut {N : ℕ} (f : S → Fin N) : S → ℕ := fun i => (f i).val

omit [Fintype S] in
theorem cut_inj (N : ℕ) : Function.Injective (cut (N := N) (S := S)) := by
  intro a b h
  exact funext fun i => Fin.ext (congrFun h i)

theorem box_expansion (N : ℕ) (σ : ℝ) :
    (∏ i, ∑ n ∈ Finset.range N, ratio σ (Ideal.absNorm (P i).asIdeal) ^ n) =
      ∑ f : S → Fin N, (Ideal.absNorm (marked P (cut f)).val : ℝ) ^ (-(2 * σ)) := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [marked, cut, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, ratio]
  rw [← Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_comm]

def euler (σ : ℝ) :=
  ∏ i, (1 - ratio σ (Ideal.absNorm (P i).asIdeal))⁻¹

theorem euler_pos {σ : ℝ} (hs : 0 < σ) : 0 < euler P σ := by
  refine Finset.prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr ?_)
  exact (ratio_bounds hs (primeIdeal_absNorm_gt_one F (P i))).2

theorem tendsto_box {σ : ℝ} (hs : 0 < σ) : Tendsto (fun N => ∏ i, ∑ n ∈ Finset.range N,
    ratio σ (Ideal.absNorm (P i).asIdeal) ^ n) atTop (𝓝 (euler P σ)) := by
  apply tendsto_finsetProd
  intro i _
  have h := ratio_bounds hs (primeIdeal_absNorm_gt_one F (P i))
  exact (hasSum_geometric_of_lt_one h.1.le h.2).tendsto_sum_nat

/-- The sole analytic input on the right is the zeta value to the right of one. -/
theorem euler_bound (w : RealPlace F) (hp : Function.Injective P)
    {R : ℝ} (hR : 1 ≤ R) (hn : ¬Many 8 (rank F + Fintype.card S + 1) (R ^ 8))
    {σ τ : ℝ} (hs : 0 < σ) (ht : 1 < 2 * τ) (hst : τ = σ + 7/16) :
    factor F σ * euler P σ ≤
      16 * R * (factor F τ * (dedekindZeta F ((2 * τ : ℝ) : ℂ)).re) := by
  refine le_of_tendsto ((tendsto_box P hs).const_mul _) (.of_forall fun N => ?_)
  rw [box_expansion]
  exact no_many_bound P cut w hp (cut_inj N) hR hn hs ht hst

theorem log_euler {σ : ℝ} (hs : 0 < σ) :
    Real.log (euler P σ) = ∑ i, gain σ (Ideal.absNorm (P i).asIdeal) := by
  rw [euler, Real.log_prod (fun i _ => (inv_pos.mpr (sub_pos.mpr
    (ratio_bounds hs (primeIdeal_absNorm_gt_one F (P i))).2)).ne')]
  simp only [Real.log_inv, gain]

end PositiveUnits
