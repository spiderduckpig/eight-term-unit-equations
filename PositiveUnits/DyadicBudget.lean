module

public import PositiveUnits.DyadicCharge
public import PositiveUnits.Rate

/-!
# A uniform Euler estimate, including the price of the marked window

A subsequence result alone does not suffice for rank interpolation.
If the claimed bound fails arbitrarily late, first restrict to bad
indices and then apply compactness to that family. The same prime
budget pays for the omitted tail and the primes in the window.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Dyadic

def charge (F : Type) [Field F] [NumberField F] :=
  ∑ n ∈ window cutoff, normalizedPrimeNormCount F (n+2) * cost ((n:ℝ)+2)

structure Budget (F : Type) [Field F] [NumberField F] (s : ℝ) : Prop where
  window : charge F ≤ 0.3811
  combined : log (dedekindZeta F (s:ℂ)).re / deg F - windowCost F cutoff s +
    charge F / 310 ≤ 0.3811/310

theorem budget_often (Ks : ℕ → Type) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (hd : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (disc : ∀ j, log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    (hz : ∀ j, OnLine (Ks j)) {s : ℝ} (hs : 1 < s) :
    ∃ j, Budget (Ks j) s := by
  obtain ⟨beta,φ,hφ,hb,hcounts,hl⟩ :=
    exists_subsequence_normalized_dedekindZeta_limits Ks
  obtain ⟨hsum,hcap⟩ := mixed_budget (fun j => Ks (φ j)) beta hcounts
    (hd.comp hφ.tendsto_atTop) (.of_forall fun j => disc (φ j)) (.of_forall fun j => hz (φ j))
  have hc := hcap.trans Analytic.cap_upper
  have hn (q : ℕ) : 0 ≤ beta q*cost ((q:ℝ)+2) :=
    mul_nonneg (hb q).1 (cost_pos (by linarith [Nat.cast_nonneg (α:=ℝ) q])).le
  have hp := (hsum.sum_le_tsum (window cutoff) (fun q _ => hn q)).trans hc
  have he := omitted_difference cutoff beta hb (fun q : ℕ => cost q) (by
    push_cast; exact hsum) (c:=310) hs (fun _ hq => tail_charge hq hs.le)
  push_cast at he
  have ht := tendsto_finsetSum (window cutoff) fun n _ =>
    (hcounts n).mul_const (cost ((n:ℝ)+2))
  have hl' := ((hl s hs).sub (tendsto_finsetSum (window cutoff) fun n _ =>
    (hcounts n).mul_const (primeEulerLog (n+2) s))).add (ht.div_const 310)
  have h₀ : ∀ᶠ j in atTop, charge (Ks (φ j)) < 0.3811 :=
    ht.eventually (gt_mem_nhds (hp.trans_lt (by norm_num : (381:ℝ)/1000 < 0.3811)))
  have h₁ : ∀ᶠ j in atTop, log (dedekindZeta (Ks (φ j)) (s:ℂ)).re / deg (Ks (φ j)) -
      windowCost (Ks (φ j)) cutoff s + charge (Ks (φ j)) / 310 < 0.3811/310 :=
    hl'.eventually (gt_mem_nhds (by linarith only [he,hc]))
  obtain ⟨j,hj,hj'⟩ := (h₀.and h₁).exists
  exact ⟨φ j,hj.le,hj'.le⟩

theorem budget_eventually (Ks : ℕ → Type) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (hd : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (disc : ∀ j, log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    (hz : ∀ j, OnLine (Ks j)) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ j in atTop, Budget (Ks j) s := by
  rw [eventually_atTop]
  by_contra! hn
  choose f hf hbad using hn
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  obtain ⟨i,hi⟩ := budget_often (fun n => Ks (f n)) (hd.comp ht)
    (fun n => disc (f n)) (fun n => hz (f n)) hs
  exact hbad i hi

end PositiveUnits.Dyadic
