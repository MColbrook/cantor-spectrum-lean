module

public import Cantor.ThinSpectrum.IdentityGap
public import Cantor.ThinSpectrum.PeriodicApproximation

/-!
# Unconditional actual exponentially thin periodic approximations

All inputs of the finite-family construction are now proved from the original
continuous real periodic potential: actual small gap opening, compact genuine
resolvent cover, continuous long-block concatenation, actual Floquet spectrum,
phase derivative estimates and actual periodic edge counting. The output
retains the exact exp(-sqrt(period)) interval width and a linear period count.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators
open scoped BoundedContinuousFunction

theorem exists_large_periodic_cover (V : ℝ →ᵇ ℝ) {T epsilon R : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hepsilon : 0 < epsilon) (hR : 0 ≤ R) (A : ℝ) :
    ∃ N : ℕ, 0 < N ∧ A ≤ (N:ℝ)*T ∧ ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖U-V‖ < epsilon ∧ ∃ S : Finset ℝ,
      (S.card:ℝ) ≤ spectralCoverCoefficient V R epsilon*((N:ℝ)*T) ∧
      ∀ E∈schrodingerSpectrum U ∩ Icc (-R) R, ∃ a∈S,
        E∈Icc a (a+Real.exp (-Real.sqrt ((N:ℝ)*T))) := by
  apply exists_large_periodic_cover_from_pointwise V hT hepsilon hR hper _ A
  intro E _hE
  exact exists_small_superperiod_resolvent_perturbation V (energy := E) hT hper hepsilon

#print axioms exists_large_periodic_cover

end Cantor.ThinSpectrum
