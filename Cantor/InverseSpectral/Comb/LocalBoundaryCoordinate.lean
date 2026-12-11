module

public import TauCeti.Analysis.Complex.Conformal.Reflection.LocalImage
public import TauCeti.Analysis.Complex.Conformal.Reflection.Line
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import all Mathlib.Basic.Complex.Basic

/-! # A genuine local real-symmetric coordinate from oriented boundary data

The source boundary derivative and the actual real boundary condition
determine the derivative of the Schwarz-reflected holomorphic map.
Its strict derivative and conjugation symmetry are proved, so canonical
local half-plane image theorems apply even to tangential approaches.
No local inverse, boundary injectivity or side-selection oracle is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set TauCeti UpperHalfPlane
open scoped Topology ComplexConjugate

theorem exists_local_symmetric_boundary_coordinate {F : ℂ → ℂ} {p d R : ℝ} {a L : ℂ}
    (hR : 0 < R)
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hline : ∀x : ℝ,|x-p| < R → (a*(F (x:ℂ)-F (p:ℂ))).im = 0)
    (hboundary : HasDerivAt (fun x : ℝ => F (x:ℂ)) L p)
    (hder : a*L = (d:ℂ)) :
    ∃P : ℂ → ℂ,DifferentiableOn ℂ P (ball (p:ℂ) R) ∧
      P (p:ℂ) = 0 ∧ HasStrictDerivAt P (d:ℂ) (p:ℂ) ∧
      (∀z∈ball (p:ℂ) R,P (conj z) = conj (P z)) ∧
      EqOn P (fun z => a*(F z-F (p:ℂ)))
        (ball (p:ℂ) R ∩ {z : ℂ | 0 ≤ z.im}) := by
  let H : ℂ → ℂ := fun z => a*(F z-F (p:ℂ))
  have hHc : ContinuousOn H {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.mul (hFc.sub continuousOn_const)
  have hHd : DifferentiableOn ℂ H upperHalfPlaneSet :=
    (hFd.sub_const _).const_mul a
  have hs : MapsTo (fun z : ℂ => conj z) (ball (p:ℂ) R) (ball (p:ℂ) R) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    have heq : conj z-(p:ℂ) = conj (z-(p:ℂ)) := by rw [map_sub,Complex.conj_ofReal]
    rw [heq,norm_conj]
    exact mem_ball_iff_norm.mp hz
  have hreal (z : ℂ) (hz : z ∈ ball (p:ℂ) R) (hzi : z.im = 0) : (H z).im = 0 := by
    have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hzi])
    have hdist : |z.re-p| < R := by
      rw [heq,mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hz
      exact hz
    change (a*(F z-F (p:ℂ))).im = 0
    rw [heq]
    exact hline z.re hdist
  obtain ⟨P,hPd,hPH,hsym⟩ := exists_differentiableOn_eqOn_lineReflection_of_symmetric
    (p:=(0:ℂ)) (a:=1) (q:=0) (b:=1) (f:=H)
    (by norm_num) (by norm_num) isOpen_ball
    (by simpa only [sub_zero,div_one,zero_add,one_mul] using hs)
    (hHc.mono (by intro z hz;have hzi : 0 ≤ ((z-0)/1).im := hz.2;change 0 ≤ z.im;simpa only [sub_zero,div_one] using hzi))
    (hHd.mono (by intro z hz;have hzi : 0 < ((z-0)/1).im := hz.2;change 0 < z.im;simpa only [sub_zero,div_one] using hzi))
    (by intro z hz hzi;simpa only [sub_zero,div_one] using hreal z hz (by simpa only [sub_zero,div_one] using hzi))
  have hmatch : EqOn P H (ball (p:ℂ) R ∩ {z : ℂ | 0 ≤ z.im}) := by
    simpa only [sub_zero,div_one] using hPH
  have hpball : (p:ℂ) ∈ ball (p:ℂ) R := mem_ball_self hR
  have hP0 : P (p:ℂ) = 0 := by
    rw [hmatch ⟨hpball,by simp⟩]
    simp only [H,sub_self,mul_zero]
  have hanalytic : AnalyticAt ℂ P (p:ℂ) := hPd.analyticOnNhd isOpen_ball _ hpball
  have hPder := (hPd.differentiableAt (isOpen_ball.mem_nhds hpball)).hasDerivAt
  have hboundaryH : HasDerivAt (fun x : ℝ => H (x:ℂ)) (d:ℂ) p := by
    simpa only [H,hder] using (hboundary.sub_const (F (p:ℂ))).const_mul a
  have hboundaryP : HasDerivAt (fun x : ℝ => P (x:ℂ)) (d:ℂ) p := by
    apply hboundaryH.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds p hR] with x hx
    have hxc : (x:ℂ) ∈ ball (p:ℂ) R := by
      simpa only [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs] using hx
    exact hmatch ⟨hxc,by simp⟩
  have hD : deriv P (p:ℂ) = (d:ℂ) := hPder.comp_ofReal.unique hboundaryP
  refine ⟨P,hPd,hP0,?_,?_,hmatch⟩
  · simpa only [hD] using hanalytic.hasStrictDerivAt
  · intro z hz
    simpa only [sub_zero,div_one,zero_add,one_mul] using hsym z hz

#print axioms exists_local_symmetric_boundary_coordinate

end Cantor.InverseSpectral.Comb
