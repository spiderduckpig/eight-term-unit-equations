module

public import UnitDistance.MixedTower.Zeta.Completion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-!
# Critical-line input for the prime-ideal estimates

We use the critical-line argument of the fixed arithmetic dependency,
with the same instantiation as in UnitDistance.MixedTower.Reduction.
Import only the modules needed for this step.
-/
public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open NumberField UnitDistance UnitDistance.MixedTower
namespace PositiveUnits

open OAI.NumberTheory.ExtendedRiemannHypothesis in
theorem online (K : Type) [Field K] [NumberField K] : Octic.Critical.OnLine K := by
  have h := critical_line_of_comparison Primes.primeTarget hasDigitPrimes
    arithmeticBound gainLowerBound
  obtain ⟨g,hd,h1,hg,hz⟩ := h K
  exact Zeta.online K hd h1 hg hz

end PositiveUnits
