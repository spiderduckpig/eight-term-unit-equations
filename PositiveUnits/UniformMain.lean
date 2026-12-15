module

public import PositiveUnits.UniformLayer
public import PositiveUnits.UniformCover
public import PositiveUnits.UniformSequence

/-!
# Independent eight-term solutions in every sufficiently large rank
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

open UnitDistance.MixedTower
open Independent

theorem many : ∀ᶠ r : ℕ in atTop, ManyFull r (((131001:ℝ)/100000)^r) := by
  obtain ⟨s,t,m,es,et,hinc⟩ := pairs
  obtain ⟨σ,v⟩ := exists_input
  let d := fun j => Module.finrank ℚ (fixed t j)
  have ht : Tendsto d atTop atTop := fixed_growth t
  have hd (j) : d (j+1) = 2*d j := by
    unfold d
    rw [et,et,← Nat.add_assoc,pow_succ,mul_comm]
  have he (j) : deg (fixed t j) = 2 * deg (fixed s j) := by
    unfold deg
    rw [et,es,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  have qp (j : ℕ) : Profile (fixed s j) := layer_profile (s.layer j)
  have hp (j : ℕ) : Profile (fixed t j) := layer_profile (t.layer j)
  have hs : 1 < 2*(σ+7/16) := by linarith only [v.old.lo]
  have hw := budget_eventually (fun j => fixed s j) (fixed_growth s)
    (fun j => (qp j).disc) (fun j => online (fixed s j)) hs
  have hz := budget_eventually (fun j => fixed t j) (fixed_growth t)
    (fun j => (hp j).disc) (fun j => online (fixed t j)) hs
  have hz' := Dyadic.budget_eventually (fun j => fixed t j) (fixed_growth t)
    (fun j => (hp j).disc) (fun j => online (fixed t j)) hs
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((fixed_growth s).eventually (eventually_ge_atTop 1000000000)).and (hw.and (hz.and hz')))
  filter_upwards [cover d ht hd N] with r h
  obtain ⟨j,hj,hlo,hhi⟩ := h
  obtain ⟨hdeg,hwj,hzj,hzj'⟩ := hN j hj
  obtain ⟨i⟩ := hinc j
  exact interval (qp j) (hp j) v (by unfold deg; exact_mod_cast hdeg)
    (he j) i hwj hzj hzj' r hlo hhi

/-- For every sufficiently large r, a single group of exact rank r
works for both counts. The coordinates of each solution are independent
over ℚ and multiplicatively independent. -/
theorem eight : ∀ᶠ r : ℕ in atTop, Result r (((131001:ℝ)/100000)^r) (((131:ℝ)/100)^r) := by
  have ha : (0:ℝ) < 131/100 := by norm_num
  have hab : (131:ℝ)/100 < 131001/100000 := by norm_num
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hab)
  filter_upwards [many,ht.eventually (eventually_ge_atTop (8^8))] with r hr hh
  rw [div_pow,le_div_iff₀ (pow_pos ha _)] at hh
  exact result hr (by rwa [mul_comm])

end PositiveUnits.Uniform
