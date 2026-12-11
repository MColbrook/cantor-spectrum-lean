module

public import Cantor.InverseSpectral.Realization.Boundary.Contraction
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Connected.Basic

/-! # The complement of a proper real carrier is preconnected

Adding any subset of the real boundary to the upper half-plane preserves
preconnectedness by the canonical closure theorem. Reflection gives the
lower half, and one real point outside the carrier joins the two pieces.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem isPreconnected_realCarrier_compl {K : Set ℝ} {a : ℝ} (ha : a∉K) :
    IsPreconnected (realCarrier K)ᶜ := by
  let U : Set ℂ := (realCarrier K)ᶜ∩{z : ℂ|0≤z.im}
  have hHsub : upperHalfPlaneSet⊆U := by
    intro z hz
    have hzi : 0<z.im := hz
    change z∈(realCarrier K)ᶜ ∧ 0≤z.im
    exact ⟨fun h=>(ne_of_gt hzi) h.1,hzi.le⟩
  have hUclosure : U⊆closure upperHalfPlaneSet := by
    intro z hz
    simpa [upperHalfPlaneSet] using hz.2
  have hU : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected.subset_closure hHsub hUclosure
  have hC : IsPreconnected (conj '' U) := hU.image _ continuous_conj.continuousOn
  have haU : (a : ℂ)∈U := ⟨fun h=>ha (by simpa only [ofReal_re] using h.2),by simp⟩
  have hinter : (U∩conj '' U).Nonempty :=
    ⟨(a : ℂ),haU,⟨(a : ℂ),haU,by simp⟩⟩
  have hUnion := IsPreconnected.union' hinter hU hC
  have hEq : U∪conj '' U=(realCarrier K)ᶜ := by
    ext z
    constructor
    · rintro (hz | ⟨w,hw,rfl⟩)
      · exact hz.1
      · intro h
        apply hw.1
        exact ⟨by simpa only [conj_im,neg_eq_zero] using h.1,by simpa only [conj_re] using h.2⟩
    · intro hz
      by_cases him : 0≤z.im
      · exact Or.inl ⟨hz,him⟩
      · refine Or.inr ⟨conj z,⟨?_,?_⟩,by simp⟩
        · intro h
          apply hz
          exact ⟨by simpa only [conj_im,neg_eq_zero] using h.1,by simpa only [conj_re] using h.2⟩
        · change 0≤(conj z).im
          simpa only [conj_im,neg_nonneg] using (le_of_not_ge him)
  rwa [hEq] at hUnion

#print axioms isPreconnected_realCarrier_compl

end Cantor.InverseSpectral.InfiniteAbel
