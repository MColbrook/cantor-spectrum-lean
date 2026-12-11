module

public import Cantor.InverseSpectral.Realization.Boundary.UnboundedComparison
public import Cantor.Operators.FiniteMartinInfinity

/-! # Actual finite Martin monotonicity under filling spectral gaps

The genuine Martin functions have the same proved additive free tail.
Their difference is harmonic on the smaller Denjoy domain and
nonpositive on its actual spectral carrier. The proved unbounded
comparison theorem therefore gives the order everywhere. No domain
monotonicity property is assumed for these actual spectral maps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set TauCeti InnerProductSpace Bornology
open scoped Topology

theorem finiteMartin_le_of_spectrum_subset {m n : ℕ}
    (D : FiniteGapData m) (F : FiniteGapData n) (hsub : F.finiteBands⊆D.finiteBands) :
    ∀z : ℂ, D.finiteMartin z≤F.finiteMartin z := by
  have hcarrier : realCarrier F.finiteBands⊆realCarrier D.finiteBands :=
    fun _ hz => ⟨hz.1,hsub hz.2⟩
  have hF : HarmonicOnNhd F.finiteMartin (realCarrier D.finiteBands)ᶜ :=
    F.harmonicOnNhd_finiteMartin.mono (compl_subset_compl.mpr hcarrier)
  have hu : SubharmonicOn (fun z => D.finiteMartin z-F.finiteMartin z)
      (realCarrier D.finiteBands)ᶜ :=
    (D.harmonicOnNhd_finiteMartin.sub hF).subharmonicOn
  have htail : Tendsto (fun z => D.finiteMartin z-F.finiteMartin z) (cobounded ℂ) (𝓝 0) := by
    have h := D.tendsto_finiteMartin_sub_freeMartin.sub F.tendsto_finiteMartin_sub_freeMartin
    convert h using 1
    · funext z
      ring
    · simp
  have hnonpos := subharmonic_nonpos_of_zero_cobounded (isClosed_realCarrier D.isClosed_finiteBands)
    hu (D.continuous_finiteMartin.sub F.continuous_finiteMartin)
    (fun z hz => by
      rw [D.finiteMartin_zero_on_spectrum hz,zero_sub]
      exact neg_nonpos.mpr (F.finiteMartin_nonneg z))
    htail
  exact fun z => sub_nonpos.mp (hnonpos z)

#print axioms finiteMartin_le_of_spectrum_subset

end Cantor.InverseSpectral.Realization.Boundary
