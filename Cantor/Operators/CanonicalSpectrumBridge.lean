module

public import Cantor.Operators.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation

/-!
# Agreement with the canonical unbounded spectral library

The project initially checked its genuine bounded-inverse spectrum interface
using only Mathlib on Lean 4.35. This bridge identifies those exact definitions
with canonical TauCeti's definitions, so the canonical spectral PVM applies to
the already constructed actual continuum operators without replacing them.

Target: canonical TauCeti 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0 and its
pinned Lean 4.37.0-rc1/Mathlib dependency. No spectrum is assigned by fiat.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isResolventAt_iff_canonical (A : H →ₗ.[ℂ] H) (z : ℂ)
    (R : H →L[ℂ] H) :
    IsResolventAt A z R ↔ LinearPMap.IsResolventAt A z R := by
  constructor
  · intro h
    exact ⟨h.mem_domain, h.smul_sub_apply, h.apply_smul_sub⟩
  · intro h
    exact ⟨h.mem_domain, h.smul_sub_apply, h.apply_smul_sub⟩

theorem resolventSet_eq_canonical (A : H →ₗ.[ℂ] H) :
    resolventSet A = LinearPMap.resolventSet A := by
  ext z
  rw [mem_resolventSet_iff, LinearPMap.mem_resolventSet_iff]
  exact exists_congr (isResolventAt_iff_canonical A z)

theorem complexSpectrum_eq_canonical (A : H →ₗ.[ℂ] H) :
    complexSpectrum A = LinearPMap.spectrum A := by
  ext z
  rw [LinearPMap.mem_spectrum_iff]
  change z ∉ resolventSet A ↔ z ∉ LinearPMap.resolventSet A
  rw [resolventSet_eq_canonical]

theorem realSpectrum_eq_canonical (A : H →ₗ.[ℂ] H) :
    realSpectrum A = LinearPMap.realSpectrum A := by
  ext x
  change (x : ℂ) ∈ complexSpectrum A ↔ x ∈ LinearPMap.realSpectrum A
  rw [complexSpectrum_eq_canonical]
  exact LinearPMap.mem_realSpectrum_iff.symm

end Cantor.Operators

#print axioms Cantor.Operators.realSpectrum_eq_canonical
