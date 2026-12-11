module

public import Cantor.InverseSpectral.Comb.NoHoles
public import Cantor.InverseSpectral.Comb.Connected
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-! # Constructed conformal maps for actual summable-height combs

The actual domain is proved open, connected and without bounded holes.
The canonical proved Riemann mapping theorem then constructs a holomorphic
map with holomorphic inverse, and an interior normalized map. No conformal
map or injectivity assertion is assumed. The spectral boundary/asymptotic
normalization at infinity is a later obligation.

Reuse: Tau Ceti contributors, Apache-2.0, canonical commit
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric TauCeti

variable {J : Type*} (D : Comb.Data J)

theorem isSimplyConnected_domain : IsSimplyConnected D.domain :=
  TauCeti.isSimplyConnected_of_filledHull_subset D.isOpen_domain D.isConnected_domain
    D.filledHull_domain_subset

theorem domain_ne_univ : D.domain≠univ := by
  intro heq
  have hz : (0:ℂ)∈D.domain := heq.symm ▸ mem_univ 0
  exact (lt_irrefl (0:ℝ)) hz.1

theorem exists_map_with_inverse :
    ∃ f : ℂ→ℂ, BijOn f D.domain (ball 0 1) ∧ DifferentiableOn ℂ f D.domain ∧
      DifferentiableOn ℂ (Function.invFunOn f D.domain) (ball 0 1) ∧
      LeftInvOn (Function.invFunOn f D.domain) f D.domain ∧
      RightInvOn (Function.invFunOn f D.domain) f (ball 0 1) :=
  TauCeti.exists_bijOn_ball_differentiableOn_invFunOn D.isOpen_domain
    D.isSimplyConnected_domain D.domain_ne_univ

theorem exists_normalized_map {z0 : ℂ} (hz0 : z0∈D.domain) :
    ∃ f : ℂ→ℂ, IsNormalizedRiemannMapOn f D.domain z0 :=
  TauCeti.exists_isNormalizedRiemannMapOn D.isOpen_domain D.isSimplyConnected_domain
    D.domain_ne_univ hz0

#print axioms isSimplyConnected_domain
#print axioms domain_ne_univ
#print axioms exists_map_with_inverse
#print axioms exists_normalized_map

end Cantor.InverseSpectral.Comb.Data
