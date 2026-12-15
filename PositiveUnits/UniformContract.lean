module

public import PositiveUnits.Rate
public import UnitDistance.RelativeEuler

/-!
# The normalized prime count decreases in an extension
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Uniform

open DedekindResidue

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]

def density : ℝ := (Fintype.card (Blocks F basicCut):ℝ)/deg F

theorem density_mul : density F * deg F = (Fintype.card (Blocks F basicCut):ℝ) :=
  div_mul_cancel₀ _ (deg_pos F).ne'

/-- A prime above p can only have larger norm, and there are at most
[K:F] primes above each p, whether ramified, split or inert. -/
theorem blocks_le [Algebra F K] (W : Cutoff) :
    Fintype.card (Blocks K W) ≤ Fintype.card (Blocks F W) * Module.finrank F K := by
  let T := Σ i : Blocks F W, PrimeFiber F K (marks F W i)
  have ex (a : Blocks K W) : ∃ t : T, t.2.val = marks K W a := by
    let P := marks K W a
    let p := P.under (𝓞 F)
    have hp := primeIdeal_absNorm_gt_one F p
    have hb := primeFiber_norm_le F K p ⟨P,rfl⟩
    have he : Ideal.absNorm P.asIdeal = a.1.val+2 := a.2.property
    have hw := mem_window.mp a.1.property
    change Ideal.absNorm p.asIdeal ≤ Ideal.absNorm P.asIdeal at hb
    let n := Ideal.absNorm p.asIdeal - 2
    have hn : n+2 = Ideal.absNorm p.asIdeal := by unfold n; omega
    have h : n ∈ window W := mem_window.mpr (by omega)
    exact ⟨⟨⟨⟨n,h⟩,⟨p,hn.symm⟩⟩,⟨P,rfl⟩⟩,rfl⟩
  choose f hf using ex
  have hi : Function.Injective f := by
    intro a b h
    apply marks_inj K W
    rw [← hf,← hf,h]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  unfold T
  rw [Fintype.card_sigma]
  refine (sum_le_sum fun i _ => primeFiber_card_le F K (marks F W i)).trans_eq ?_
  simp

theorem density_mono (i : F →+* K) : density K ≤ density F := by
  let := i.toAlgebra
  unfold density
  have ht : deg K = deg F * (Module.finrank F K:ℝ) := by
    unfold deg
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hp : 0 < (Module.finrank F K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (Fintype.card (Blocks K basicCut):ℝ) ≤
      (Fintype.card (Blocks F basicCut):ℝ) * Module.finrank F K := by
    exact_mod_cast blocks_le F K basicCut
  refine (div_le_div_of_nonneg_right hc (deg_pos K).le).trans_eq ?_
  rw [ht,mul_div_mul_right _ _ hp.ne']

end PositiveUnits.Uniform
