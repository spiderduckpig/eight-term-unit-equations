module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Tactic.Ring

/-!
# A projective Frobenius congruence for integral ideals

If a and b lie in I, then a^q b − b^q a belongs to P I^(q+1)
at each prime of norm q, even when both entries vanish modulo P.
No choice of principal generator of I or assumption of coprimality
is needed. This is the local step in the height lower bound.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace PositiveUnits.Independent

variable {R : Type*} [CommRing R] {I P : Ideal R}

private theorem power_congr {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    (h : a-b ∈ P * I) (n : ℕ) : a^n - b^n ∈ P * I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1) - b^(n+1) = (a^n-b^n)*a + (a-b)*b^n by ring]
    apply Ideal.add_mem
    · rw [pow_succ, ← mul_assoc]
      exact Ideal.mul_mem_mul ih ha
    · rw [pow_succ', ← mul_assoc]
      exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow hb _)

/-- Homogeneous expression vanishing on the projective line over F_q. -/
def cross (q : ℕ) (a b : R) := a^q * b - b^q * a

private theorem cross_congr {q : ℕ} (hf : ∀ t : R, t^q-t ∈ P) {a b t : R}
    (ha : a ∈ I) (hb : b ∈ I) (h : a - t*b ∈ P * I) :
    cross q a b ∈ P * I^(q+1) := by
  have hc := power_congr ha (I.mul_mem_left _ hb) h q
  rw [show cross q a b = (a^q - (t*b)^q)*b - (a-t*b)*b^q + (t^q-t)*b^(q+1)
    by unfold cross; rw [mul_pow]; ring]
  apply Ideal.add_mem
  · apply Ideal.sub_mem
    · rw [pow_succ, ← mul_assoc]
      exact Ideal.mul_mem_mul hc hb
    · rw [pow_succ', ← mul_assoc]
      exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow hb _)
  · exact Ideal.mul_mem_mul (hf _) (Ideal.pow_mem_pow hb _)

variable [IsDedekindDomain R]

private theorem local_line (hp : P.IsMaximal) {a b : R} (ha : a ∈ I)
    (hb : b ∈ I) (hn : b ∉ P * I) : ∃ t : R, a-t*b ∈ P * I := by
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hb)
  have ht : J ⊔ P = ⊤ := by
    by_contra h
    have hj : J ≤ P := le_sup_left.trans_eq (hp.eq_of_le h le_sup_right).symm
    apply hn
    rw [mul_comm]
    have hh : Ideal.span {b} ≤ I * P := by
      rw [hJ]
      exact Ideal.mul_mono le_rfl hj
    exact hh (Ideal.mem_span_singleton_self _)
  have he : Ideal.span {b} ⊔ P * I = I := by
    rw [hJ, mul_comm P, ← Ideal.mul_sup, ht, Ideal.mul_top]
  obtain ⟨t,c,hc,htc⟩ := Ideal.mem_span_singleton_sup.mp (he.symm ▸ ha :
    a ∈ Ideal.span {b} ⊔ P * I)
  exact ⟨t, by rw [← htc,add_sub_cancel_left]; exact hc⟩

theorem cross_mem {q : ℕ} (hp : P.IsMaximal) (hf : ∀ t : R, t^q-t ∈ P)
    {a b : R} (ha : a ∈ I) (hb : b ∈ I) : cross q a b ∈ P * I^(q+1) := by
  by_cases h : b ∈ P * I
  · have hc := cross_congr hf hb ha (t := 0) (by simpa using h)
    simpa only [cross, neg_sub] using (P * I^(q+1)).neg_mem hc
  obtain ⟨t,ht⟩ := local_line hp ha hb h
  exact cross_congr hf ha hb ht

theorem cross_divisible {q : ℕ} {α : Type*} [Fintype α]
    (f : α → Ideal R) (hi : Function.Injective f) (hp : ∀ i, (f i).IsMaximal)
    (hf : ∀ i (t : R), t^q-t ∈ f i) {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    (hI : I ≠ 0) :
    I^(q+1) * (∏ i, f i) ∣ Ideal.span {cross q a b} := by
  have hd : I^(q+1) ∣ Ideal.span {cross q a b} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, pow_succ]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) hb)
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hb _) ha)
  obtain ⟨J,hJ⟩ := hd
  rw [hJ]
  apply mul_dvd_mul_left
  apply Fintype.prod_dvd_of_coprime
  · exact fun i j hij => Ideal.isCoprime_iff_sup_eq.mpr
      ((hp i).coprime_of_ne (hp j) (hi.ne hij))
  intro i
  have h : I^(q+1) * f i ∣ Ideal.span {cross q a b} := by
    rw [mul_comm,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact cross_mem (hp i) (hf i) ha hb
  rw [hJ] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hI)).mp h

variable [Infinite R]

theorem residue_fixed (hp : P.IsMaximal) (hn : Ideal.absNorm P ≠ 0) (t : R) :
    t^Ideal.absNorm P - t ∈ P := by
  let _ : P.IsMaximal := hp
  let _ := Ideal.Quotient.field P
  let _ : Finite (R ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp hn
  let _ : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hc : Ideal.absNorm P = Fintype.card (R ⧸ P) := by
    change Nat.card (R ⧸ P) = _
    rw [Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero, hc]
  exact FiniteField.pow_card _

end PositiveUnits.Independent
