module

public import Cantor.InverseSpectral.Comb.LocalBoundaryCoordinate

/-! # The genuine inverse limit from the oriented side of a boundary arc

A positive normalized boundary derivative and actual Schwarz reflection
give local half-plane coverage by the canonical strict-derivative image
theorem. Global injectivity on the original upper half-plane identifies
those local preimages with its actual inverse. The source neighborhood
can be arbitrarily small, proving the full inverse limit from the
correct target side, including tangential approaches.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set TauCeti UpperHalfPlane Function
open scoped Topology ComplexConjugate

theorem tendsto_inverse_from_oriented_boundary_side {F : ℂ → ℂ} {p d R : ℝ} {a L : ℂ}
    (hR : 0 < R) (hd : 0 < d)
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hinj : InjOn F upperHalfPlaneSet)
    (hline : ∀x : ℝ,|x-p| < R → (a*(F (x:ℂ)-F (p:ℂ))).im = 0)
    (hboundary : HasDerivAt (fun x : ℝ => F (x:ℂ)) L p)
    (hder : a*L = (d:ℂ)) :
    Tendsto (invFunOn F upperHalfPlaneSet)
      (𝓝[{w : ℂ | 0 < (a*(w-F (p:ℂ))).im}] (F (p:ℂ))) (𝓝 (p:ℂ)) := by
  obtain ⟨P,hPd,hP0,hPder,hsym,hmatch⟩ :=
    exists_local_symmetric_boundary_coordinate hR hFc hFd hline hboundary hder
  have ha : a ≠ 0 := by
    intro heq
    rw [heq,zero_mul] at hder
    exact (Complex.ofReal_ne_zero.mpr hd.ne') hder.symm
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hsym' : ∀ᶠz : ℂ in 𝓝 (p:ℂ),P (conj z) = conj (P z) := by
    filter_upwards [ball_mem_nhds (p:ℂ) hR] with z hz
    exact hsym z hz
  obtain ⟨r,hr,_,_,delta,hdelta,himage⟩ :=
    hPder.exists_ball_image_inter_upperHalfPlane_of_conj hd hsym'
      (R:=min R epsilon) (lt_min hR hepsilon)
  have hrR : r ≤ R := hr.2.le.trans (min_le_left _ _)
  have hrepsilon : r < epsilon := hr.2.trans_le (min_le_right _ _)
  let T : ℂ → ℂ := fun w => a*(w-F (p:ℂ))
  have hT : Continuous T := by fun_prop
  have hTzero : T (F (p:ℂ)) = 0 := by simp only [T,sub_self,mul_zero]
  have hTlim : Tendsto T
      (𝓝[{w : ℂ | 0 < (a*(w-F (p:ℂ))).im}] (F (p:ℂ))) (𝓝 0) := by
    simpa only [hTzero] using (hT.tendsto (F (p:ℂ))).mono_left nhdsWithin_le_nhds
  have hsmall := Metric.tendsto_nhds.mp hTlim delta hdelta
  filter_upwards [hsmall,self_mem_nhdsWithin] with w hw hside
  have htball : T w ∈ ball (P (p:ℂ)) delta := by
    rw [hP0]
    exact hw
  have htarget : T w ∈ ball (P (p:ℂ)) delta ∩ upperHalfPlaneSet := ⟨htball,hside⟩
  rw [← himage] at htarget
  obtain ⟨⟨z,⟨hzball,hzH⟩,hzval⟩,_⟩ := htarget
  have hzR : z ∈ ball (p:ℂ) R := ball_subset_ball hrR hzball
  have hnormal := hmatch ⟨hzR,le_of_lt (show 0 < z.im from hzH)⟩
  have hsub : F z-F (p:ℂ) = w-F (p:ℂ) := by
    apply mul_left_cancel₀ ha
    exact hnormal.symm.trans hzval
  have hFzw : F z = w := by linear_combination hsub
  rw [← hFzw,hinj.leftInvOn_invFunOn hzH]
  exact (mem_ball.mp hzball).trans hrepsilon

#print axioms tendsto_inverse_from_oriented_boundary_side

end Cantor.InverseSpectral.Comb
