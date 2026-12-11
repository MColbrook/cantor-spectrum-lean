module

public import Cantor.Operators.RealBoundarySpectrum
public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-! # A genuine nonreal scalar boundary limit forces actual spectral membership -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex Filter TauCeti
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_realSpectrum_of_nonreal_scalar_boundary_limit
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H) (E : ℝ)
    {zseq : ℕ → ℂ} (hz : Tendsto zseq atTop (𝓝 (E:ℂ))) {L : ℂ}
    (hL : Tendsto (fun n => -⟪v,A.resolvent (zseq n) v⟫_ℂ) atTop (𝓝 L))
    (him : L.im≠0) : E∈A.realSpectrum := by
  by_contra hE
  have hres : (E:ℂ)∈A.resolventSet := by
    have hn : (E:ℂ)∉A.spectrum := fun h => hE (LinearPMap.mem_realSpectrum_iff.mpr h)
    exact Classical.not_not.mp ((A.mem_spectrum_iff _).not.mp hn)
  have hcont := (TauCeti.LinearPMap.analyticAt_resolvent hres).continuousAt
  have hvec := (ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.comp hcont
  have hscalar : ContinuousAt (fun z : ℂ => -⟪v,A.resolvent z v⟫_ℂ) (E:ℂ) :=
    (continuousAt_const.inner hvec).neg
  have hlim := hscalar.tendsto.comp hz
  have heq : L=-⟪v,A.resolvent (E:ℂ) v⟫_ℂ := tendsto_nhds_unique hL hlim
  have hsym := (hA.isSelfAdjoint_resolvent hres (by simp)).isSymmetric v v
  have hreal : (⟪v,A.resolvent (E:ℂ) v⟫_ℂ).im=0 := by
    have hanti := inner_im_symm (𝕜 := ℂ) v (A.resolvent (E:ℂ) v)
    change (⟪v,A.resolvent (E:ℂ) v⟫_ℂ).im=-(⟪A.resolvent (E:ℂ) v,v⟫_ℂ).im at hanti
    have hs := congrArg Complex.im hsym
    change (⟪A.resolvent (E:ℂ) v,v⟫_ℂ).im=(⟪v,A.resolvent (E:ℂ) v⟫_ℂ).im at hs
    linarith
  exact him (by rw [heq,Complex.neg_im,hreal,neg_zero])

end Cantor.Operators

#print axioms Cantor.Operators.mem_realSpectrum_of_nonreal_scalar_boundary_limit
