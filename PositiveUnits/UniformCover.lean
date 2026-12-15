module

public import PositiveUnits.UniformSplit

/-!
# The fields in each pair together cover a factor of two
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

open UnitDistance.NumberFieldAnalysis UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open Independent

variable {F : Type} [Field F] [NumberField F]

theorem interval {E : Type} [Field E] [NumberField E] (q : Profile E) (p : Profile F)
    {σ : ℝ} (v : Input σ) (hd : 1000000000 ≤ deg E) (he : deg F = 2 * deg E)
    (i : E →+* F) (hw : Budget E (2*(σ+7/16))) (hz : Budget F (2*(σ+7/16)))
    (hz' : Dyadic.Budget F (2*(σ+7/16))) (r : ℕ)
    (hlo : 0.54 * deg F ≤ r) (hhi : (r:ℝ) ≤ 1.08 * deg F) :
    ManyFull r (((131001:ℝ)/100000)^r) := by
  by_cases h : 0.80801 * deg F ≤ r
  · exact upper_interval p v.old (by linarith only [hd,he]) hz' r h hhi
  have he' : 1.08 * deg E ≤ r := by linarith only [he,hlo]
  by_cases h' : (r:ℝ) ≤ 0.78795 * deg F
  · refine high q v hd hw le_rfl (density_lb E q) (by norm_num [baseDensity]) r he' ?_
    rw [sub_self,zero_mul,add_zero]
    linarith only [h',hd,he]
  by_cases hb : 0.365 ≤ density E
  · refine high q v hd hw (by norm_num [baseDensity]) hb le_rfl r he' ?_
    unfold baseDensity
    linarith only [h,hd,he]
  exact low p v (by linarith only [hd,he]) hz
    ((density_mono E F i).trans (le_of_not_ge hb)) r (le_of_not_ge h') (le_of_not_ge h)

theorem cover (d : ℕ → ℕ) (ht : Tendsto d atTop atTop)
    (hd : ∀ j, d (j+1) = 2*d j) (N : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ j, N ≤ j ∧
      0.54 * (d j : ℝ) ≤ r ∧ (r:ℝ) ≤ 1.08 * d j := by
  filter_upwards [eventually_ge_atTop (d N)] with r hr
  have ex : ∃ j, N ≤ j ∧ 100*r ≤ 108*d j := by
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop N).and
      (ht.eventually (eventually_ge_atTop r))).exists
    exact ⟨j,hj,by omega⟩
  let j := Nat.find ex
  have hj : N ≤ j ∧ 100*r ≤ 108*d j := Nat.find_spec ex
  have hl : 54*d j ≤ 100*r := by
    by_cases h : j = N
    · rw [h]
      omega
    have hn : ¬ (N ≤ j-1 ∧ 100*r ≤ 108*d (j-1)) :=
      Nat.find_min ex (m:=j-1) (show j-1 < j by omega)
    have he : d j = 2*d (j-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hd (j-1)
    omega
  have h1 : 54*(d j:ℝ) ≤ 100*r := by exact_mod_cast hl
  have h2 : 100*(r:ℝ) ≤ 108*d j := by exact_mod_cast hj.2
  exact ⟨j,hj.1,by linarith only [h1],by linarith only [h2]⟩

end PositiveUnits.Uniform
