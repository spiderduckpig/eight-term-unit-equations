module

public import PositiveUnits.MixedBudget
public import UnitDistance.MixedTower.Analytic.Charge

/-!
# The Dedekind zeta estimate for a fixed field

We compare two cutoffs for marked prime ideals. Only the contribution of the
unmarked primes is bounded here. All selected terms are kept individually
until the rank and normalized zeta charges have both been deducted.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open NumberField Filter Topology
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics

namespace PositiveUnits

/-- Cutoffs above the four distinguished norms. -/
structure Cutoff where
  bound : ℕ
  large : 2401 < bound

def basicCut : Cutoff := ⟨16777216, by decide⟩
def sechCut : Cutoff := ⟨137438953472, by decide⟩

def window (W : Cutoff) : Finset ℕ := Finset.range (W.bound - 2)

theorem mem_window {W : Cutoff} {n : ℕ} : n ∈ window W ↔ n+2 < W.bound := by
  rw [window, Finset.mem_range]
  omega

def windowCost (F : Type) [Field F] [NumberField F] (W : Cutoff) (s : ℝ) :=
  ∑ n ∈ window W, normalizedPrimeNormCount F (n+2) * primeEulerLog (n+2) s

theorem euler_tail {q : ℕ} (hq : 16777216 ≤ q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 65536 := by
  have hr : 4096 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hq
  have hl : 16 ≤ Real.log q := by
    have hp : (2:ℝ)^24 ≤ q := by norm_num; exact hq
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Witness.Bounds.log_two_bounds.1]
  have hm : 65536 ≤ Real.log q * (Real.sqrt q+1) := by
    nlinarith
  have hpos : 0 < Real.sqrt q-1 := by linarith
  have heq : (q:ℝ)-1 = (Real.sqrt q-1)*(Real.sqrt q+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  refine (euler_upper (by omega : 1 < q) hs).trans ?_
  rw [cost, heq]
  have hp : 0 < Real.sqrt q+1 := by positivity
  field_simp
  nlinarith

private theorem compare {A B : ℕ → ℝ} {c : ℝ} (S : Finset ℕ)
    (ha : Summable A) (hb : Summable B)
    (h : ∀ q, q ∉ S → A q ≤ B q / c) :
    (∑' q, A q) - ∑ q ∈ S, A q ≤ ((∑' q, B q) - ∑ q ∈ S, B q) / c := by
  rw [← ha.sum_add_tsum_subtype_compl S, ← hb.sum_add_tsum_subtype_compl S,
    add_sub_cancel_left, add_sub_cancel_left, ← tsum_div_const]
  exact Summable.tsum_le_tsum (fun q => h q.1 q.2) (ha.subtype _)
    ((hb.subtype _).div_const _)

theorem omitted_difference (W : Cutoff) (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    (f : ℕ → ℝ) (hsum : Summable (fun q => beta q * f (q+2)))
    {c s : ℝ} (hs : 1 < s)
    (hout : ∀ q : ℕ, W.bound ≤ q → primeEulerLog q s ≤ f q / c) :
    (∑' q, beta q*primeEulerLog (q+2) s) -
      ∑ q ∈ window W, beta q*primeEulerLog (q+2) s ≤
        ((∑' q, beta q*f (q+2)) - ∑ q ∈ window W, beta q*f (q+2)) / c := by
  have hg (q : ℕ) := primeEulerLog_nonneg (q := q+2) (by omega) (zero_lt_one.trans hs)
  have ha : Summable (fun q => beta q*primeEulerLog (q+2) s) := by
    apply (summable_primeEulerLog_all_norms hs).of_nonneg_of_le
    · exact fun q => mul_nonneg (hb q).1 (hg q)
    · exact fun q => mul_le_of_le_one_left (hg q) (hb q).2
  refine compare (c := c) (window W) ha hsum ?_
  intro q hq
  have ht := hout (q+2) (not_lt.mp (mt mem_window.mpr hq))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (hb q).1

theorem omitted_le (W : Cutoff) (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f (q+2)) (hsum : Summable (fun q => beta q * f (q+2)))
    {c s : ℝ} (hc : 0 ≤ c) (hs : 1 < s)
    (hout : ∀ q : ℕ, W.bound ≤ q → primeEulerLog q s ≤ f q / c) :
    (∑' q, beta q*primeEulerLog (q+2) s) -
      ∑ q ∈ window W, beta q*primeEulerLog (q+2) s ≤ (∑' q, beta q*f (q+2)) / c :=
  (omitted_difference W beta hb f hsum hs hout).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg
      (fun q _ => mul_nonneg (hb q).1 (hf q)))) hc)

theorem charge (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    (hsum : Summable (fun q : ℕ => beta q*cost (q+2)))
    (hcap : (∑' q : ℕ, beta q*cost (q+2)) ≤ 381/1000)
    {s : ℝ} (hs : 1 < s) :
    (∑' q, beta q*primeEulerLog (q+2) s) -
      ∑ q ∈ window basicCut, beta q*primeEulerLog (q+2) s < 6/10^6 := by
  have hv (q : ℕ) : 0 ≤ cost ((q+2 : ℕ) : ℝ) :=
    (cost_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q])).le
  have ht := omitted_le basicCut beta hb (fun n => cost n) hv (by
    push_cast; exact hsum) (by norm_num : (0:ℝ) ≤ 65536) hs
      (fun _ hq => euler_tail hq hs.le)
  push_cast at ht
  linarith

/-- With the exponent fixed before extracting a subsequence, we can
prescribe any lower bound on the field degree. -/
theorem small_zeta_of (Ks : ℕ → Type) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (W : Cutoff) {s b : ℝ} (hs : 1 < s)
    (h : ∀ (beta : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ q, beta q ∈ Set.Icc (0:ℝ) 1) →
      (∀ q, Tendsto (fun j => normalizedPrimeNormCount (Ks (φ j)) (q+2)) atTop (𝓝 (beta q))) →
      (∑' q, beta q*primeEulerLog (q+2) s) -
        ∑ q ∈ window W, beta q*primeEulerLog (q+2) s < b) (N : ℕ) :
    ∃ j, N ≤ Module.finrank ℚ (Ks j) ∧
      Real.log (dedekindZeta (Ks j) s).re / (Module.finrank ℚ (Ks j) : ℝ) -
        windowCost (Ks j) W s < b := by
  obtain ⟨beta,φ,hφ,hb,hcounts,hl⟩ :=
    exists_subsequence_normalized_dedekindZeta_limits Ks
  have hd := hdegree.comp hφ.tendsto_atTop
  have hl' := (hl s hs).sub (tendsto_finsetSum (window W) fun n _ =>
    (hcounts n).mul_const (primeEulerLog (n+2) s))
  obtain ⟨j,hj,hj'⟩ := ((tendsto_atTop.mp hd N).and
    (hl'.eventually (gt_mem_nhds (h beta φ hφ hb hcounts)))).exists
  exact ⟨φ j,hj,hj'⟩

theorem small_zeta (Ks : ℕ → Type) [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (hdisc : ∀ j, Real.log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    (hz : ∀ j, OnLine (Ks j)) {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∃ j, N ≤ Module.finrank ℚ (Ks j) ∧
      Real.log (dedekindZeta (Ks j) s).re / (Module.finrank ℚ (Ks j) : ℝ) -
        windowCost (Ks j) basicCut s < 6/10^6 := by
  refine small_zeta_of Ks hdegree basicCut hs ?_ N
  intro beta φ hφ hb hcounts
  obtain ⟨hsum,hcap⟩ := mixed_budget (fun j => Ks (φ j)) beta hcounts
    (hdegree.comp hφ.tendsto_atTop) (.of_forall fun j => hdisc (φ j)) (.of_forall fun j => hz (φ j))
  exact charge beta hb hsum (hcap.trans Analytic.cap_upper) hs

end PositiveUnits
