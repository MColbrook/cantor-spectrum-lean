module

public import Cantor.InverseSpectral.Realization.Boundary.HarmonicContinuation
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Convex.SimplyConnected
public import TauCeti.Analysis.Complex.Conformal.Reflection.Basic

/-! # Constructed continuation on convex symmetric Denjoy regions

The canonical simply connected harmonic-conjugate theorem constructs the
continuation on the whole convex region. Evenness of the actual imaginary
part forces the real boundary values onto one vertical line, by the open
mapping theorem applied to G(z)+conj(G(conj z)).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane InnerProductSpace Metric TauCeti
open scoped Topology ComplexConjugate

theorem exists_analytic_continuation_on_convex_of_harmonic_imaginary
    {Theta : ℂ→ℂ} (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
    {M : ℂ→ℝ} {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : (U∩upperHalfPlaneSet).Nonempty) (hM : HarmonicOnNhd M U)
    (hIm : ∀z∈U∩upperHalfPlaneSet,(Theta z).im=M z) :
    ∃G : ℂ→ℂ, AnalyticOnNhd ℂ G U ∧ EqOn G Theta (U∩upperHalfPlaneSet) ∧
      EqOn (fun z => (G z).im) M U := by
  have hUneU : U.Nonempty := hUne.mono inter_subset_left
  obtain ⟨H,hH,hHre⟩ := hM.exists_analyticOnNhd_re_eq_of_isSimplyConnected hUo
    (hUc.isSimplyConnected hUneU)
  let V : Set ℂ := U∩upperHalfPlaneSet
  let K : ℂ→ℂ := fun z => Theta z-I*H z
  have hVo : IsOpen V := hUo.inter isOpen_upperHalfPlaneSet
  have hVc : Convex ℝ V := hUc.inter (convex_halfSpace_im_gt 0)
  have hK : AnalyticOnNhd ℂ K V :=
    ((hTheta.mono inter_subset_right).sub
      ((differentiableOn_const I).mul (hH.differentiableOn.mono inter_subset_left))).analyticOnNhd hVo
  have hKim : ∀z∈V,(K z).im=0 := by
    intro z hz
    dsimp only [K]
    simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_add,hIm z hz,hHre hz.1,sub_self]
  obtain ⟨k,hk⟩ := hK.eq_const_of_im_eq_const hKim hVo ⟨hUne,hVc.isPreconnected⟩
  have hki : k.im=0 := by
    obtain ⟨z,hz⟩ := hUne
    rw [←hk z hz]
    exact hKim z hz
  refine ⟨fun z => I*H z+k,(analyticOnNhd_const.mul hH).add analyticOnNhd_const,?_,?_⟩
  · intro z hz
    have heq := hk z hz
    change I*H z+k=Theta z
    dsimp only [K] at heq
    linear_combination -heq
  · intro z hz
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_add,hki,add_zero,hHre hz]

theorem exists_vertical_boundary_line_of_even_imaginary
    {G : ℂ→ℂ} {M : ℂ→ℝ} {U : Set ℂ} (hG : AnalyticOnNhd ℂ G U)
    (hUo : IsOpen U) (hUc : IsConnected U) (hsym : MapsTo conj U U)
    (hIm : EqOn (fun z => (G z).im) M U) (heven : ∀z,M (conj z)=M z) :
    ∃u : ℝ,∀x : ℝ,(x:ℂ)∈U → (G (x:ℂ)).re=u := by
  have hconj : DifferentiableOn ℂ (fun z => conj (G (conj z))) U :=
    differentiableOn_conj_conj_of_symmetric hsym hG.differentiableOn
  have hsum : AnalyticOnNhd ℂ (fun z => G z+conj (G (conj z))) U :=
    (hG.differentiableOn.add hconj).analyticOnNhd hUo
  have himzero : ∀z∈U,(G z+conj (G (conj z))).im=0 := by
    intro z hz
    simp only [Complex.add_im,Complex.conj_im,hIm hz,hIm (hsym hz),heven,add_neg_cancel]
  obtain ⟨k,hk⟩ := hsum.eq_const_of_im_eq_const himzero hUo hUc
  refine ⟨k.re/2,fun x hx => ?_⟩
  have heq := congrArg Complex.re (hk (x:ℂ) hx)
  simp only [Complex.add_re,Complex.conj_re,Complex.conj_ofReal] at heq
  linarith

#print axioms exists_analytic_continuation_on_convex_of_harmonic_imaginary
#print axioms exists_vertical_boundary_line_of_even_imaginary

end Cantor.InverseSpectral.Realization.Boundary
