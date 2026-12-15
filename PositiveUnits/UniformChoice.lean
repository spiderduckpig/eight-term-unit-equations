module

public import PositiveUnits.UniformSlope
public import PositiveUnits.UniformSums
public import PositiveUnits.DyadicBest

/-!
# Initial segments of the primes ordered by norm
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Real Topology Finset
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open UnitDistance.MixedTower UnitDistance.Sqrt241.Numerics
open scoped Classical

namespace PositiveUnits.Uniform

open DedekindResidue

variable {F : Type} [Field F] [NumberField F]

def Ranked (u : Finset (pool F)) : Prop :=
  ∀ i ∈ u, ∀ j : pool F, j ∉ u → i.1.val+2 ≤ j.1.val+2

private theorem first {α : Type} [Fintype α] (g : α → ℕ) (k : ℕ)
    (hk : k ≤ Fintype.card α) :
    ∃ u : Finset α, u.card = k ∧ ∀ i ∈ u, ∀ j : α, j ∉ u → g i ≤ g j := by
  obtain ⟨u,_,he,h⟩ := Dyadic.best (fun i => -(g i : ℝ)) univ
    (show k ≤ (univ:Finset α).card by simpa only [card_univ] using hk)
  refine ⟨u,he,fun i hi j hj => ?_⟩
  exact Nat.cast_le (α:=ℝ) |>.mp (neg_le_neg_iff.mp (h i hi j (mem_univ j) hj))

theorem pick (F : Type) [Field F] [NumberField F] (k : ℕ)
    (hk : k ≤ Fintype.card (pool F)) :
    ∃ u : Finset (pool F), u.card = k ∧ Ranked u :=
  first (fun i : pool F => i.1.val+2) k hk

private theorem all_mem {α : Type} [Fintype α] (g : α → ℕ) :
    ∀ i ∈ (univ:Finset α), ∀ j : α, j ∉ (univ:Finset α) → g i ≤ g j :=
  fun _ _ j hj => (hj (mem_univ j)).elim

theorem ranked_all (F : Type) [Field F] [NumberField F] : Ranked (F:=F) univ :=
  all_mem (fun i : pool F => i.1.val+2)

variable {u : Finset (pool F)}

private theorem first_bound {α : Type} [Fintype α] (g : α → ℕ) (s : Finset α)
    (h : ∀ i ∈ s, ∀ j : α, j ∉ s → g i ≤ g j) (m : ℕ) {a : ℝ}
    (h1 : a ≤ s.card) (h2 : a ≤ (univ.filter (fun i => g i ≤ m)).card) :
    a ≤ (s.filter (fun i => g i ≤ m)).card := by
  by_cases hs : ∀ i ∈ s, g i ≤ m
  · rw [filter_true_of_mem hs]
    exact h1
  push Not at hs
  obtain ⟨i,hi,hgt⟩ := hs
  refine h2.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro j hj
  have he := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨by
    by_contra hn
    exact (not_le.mpr hgt) ((h i hi j hn).trans he),he⟩

theorem Ranked.below_bound (h : Ranked u) (m : ℕ) {a : ℝ}
    (h1 : a ≤ u.card) (h2 : a ≤ (below F univ m).card) :
    a ≤ (below F u m).card :=
  first_bound (fun i : pool F => i.1.val+2) u h m h1 h2

def excess (σ t : ℝ) (q : ℕ) := max (gain σ q - t) 0

theorem Ranked.threshold (h : Ranked u) {σ : ℝ} (hs : 0 < σ) (hu : 0 < u.card) :
    ∃ t : ℝ, 0 ≤ t ∧ (u.card = Fintype.card (pool F) → t = 0) ∧
      (∑ i ∈ u, gain σ (i.1.val+2)) =
        u.card*t + sumAt F (excess σ t) * deg F := by
  let g := fun i : pool F => gain σ (i.1.val+2)
  have hg (i) : 0 ≤ g i := by
    have hq := ratio_bounds hs (by omega : 1 < i.1.val+2)
    exact neg_nonneg.mpr (log_nonpos (sub_pos.mpr hq.2).le (sub_le_self _ hq.1.le))
  by_cases he : u.card = Fintype.card (pool F)
  · have he' : u = univ := eq_univ_of_card u he
    refine ⟨0,le_rfl,fun _ => rfl,?_⟩
    rw [← sum_blocks,he',mul_zero,zero_add]
    exact sum_congr rfl fun i _ => by rw [excess,sub_zero,max_eq_left (hg i)]
  obtain ⟨a,ha,hmin⟩ := exists_min_image u g (card_pos.mp hu)
  have h₁ : (∑ i, max (g i - g a) 0) = ∑ i ∈ u, max (g i-g a) 0 := by
    symm
    refine sum_subset (subset_univ _) fun i _ hn => max_eq_right (sub_nonpos.mpr ?_)
    exact Dyadic.gain_mono hs (by omega) (h a ha i hn)
  have h₂ : (∑ i ∈ u, max (g i - g a) 0) = ∑ i ∈ u, (g i-g a) :=
    sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hmin i hi))
  refine ⟨g a,hg a,fun h => (he h).elim,?_⟩
  rw [← sum_blocks]
  change (∑ i ∈ u, g i) = u.card*g a + ∑ i, max (g i - g a) 0
  rw [h₁,h₂,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

def marked (u : Finset (pool F)) (i : ↥u) : Place F := marks F basicCut i.val

theorem marked_inj (u : Finset (pool F)) : Function.Injective (marked u) :=
  (marks_inj F basicCut).comp Subtype.val_injective

theorem log_marked (u : Finset (pool F)) {σ : ℝ} (hs : 0 < σ) :
    log (euler (marked u) σ) = ∑ i ∈ u, gain σ (i.1.val+2) := by
  rw [log_euler _ hs,← Finset.sum_attach u]
  have he (i : ↥u) : Ideal.absNorm (marked u i).asIdeal = i.val.1.val+2 := i.val.2.property
  simp only [he,Finset.attach_eq_univ]

theorem shift_total (p : Profile F) {σ : ℝ} (hs : 0 < σ) (f : Shift σ) (h : Ranked u)
    (hk : 0.287 * deg F ≤ u.card) :
    (0.035*0.287 + 0.009*(3/32)) * deg F ≤
      log (euler (marked u) σ) - log (euler (marked u) (σ+1/256)) := by
  have h1 := h.below_bound 81 (by linarith only [hk,deg_pos F]) (below81 F p)
  have h2 := h.below_bound 2401 hk (le_trans (by linarith only [deg_pos F]) (below2401 F p))
  rw [log_marked u hs,log_marked u (by positivity),← sum_sub_distrib]
  refine le_trans (b := 0.035*((below F u 2401).card:ℝ)+0.009*((below F u 81).card:ℝ))
    (by linarith only [h1,h2]) ?_
  rw [below_eq,below_eq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hq : 1 < i.1.val+2 := by omega
  split_ifs with h₁ h₂ h₃
  · linarith only [show 0.044 ≤ gain σ (i.1.val+2) - gain (σ+1/256) (i.1.val+2)
      from f.small _ hq h₂]
  · simpa only [mul_one,mul_zero,add_zero,dropAt] using f.broad _ hq h₁
  · omega
  · simpa only [mul_zero,add_zero,dropAt] using drop_nn hs hq

end PositiveUnits.Uniform
