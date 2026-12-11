module

public import Cantor.InverseSpectral.Realization.AbelianPrimitiveBoundary
public import Cantor.InverseSpectral.Realization.AbelPeriodicity
public import Cantor.InverseSpectral.PrimitiveBoundaryDerivative
import all Mathlib.Basic.Complex.Basic

/-! # Exact gap increments of the actual finite Abelian bilinear primitive

The genuine interior derivative limit gives the real boundary derivative.
Its angular pullback cancels the endpoint singularity. The actual FTC and
the true moment half-period evaluate the gap increment with its sheet sign,
slit base, period-matrix entry and factor one half.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def abelianBilinearBoundaryIntegrand (i : ℕ) (x : ℝ) : ℂ :=
  D.finiteQuasimomentumBoundary x*((x:ℂ)^i*
    (Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)*
      (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ)))

theorem tendsto_abelianBilinearProduct_boundary (i : ℕ) {x : ℝ}
    (hx : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    Tendsto (D.abelianBilinearProduct i) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.abelianBilinearBoundaryIntegrand i x)) := by
  have hpow : Tendsto (fun z : ℂ=>z^i) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((x:ℂ)^i)) :=
    (continuousAt_id.pow i).tendsto.mono_left nhdsWithin_le_nhds
  exact (D.tendsto_finiteQuasimomentum_boundary x).mul
    (hpow.mul (D.tendsto_inverseCurveRoot_of_no_endpoint hx))

theorem hasDerivAt_abelianBilinearBoundary (i : ℕ) {x : ℝ}
    (hx : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    HasDerivAt (D.abelianBilinearBoundary i) (D.abelianBilinearBoundaryIntegrand i x) x := by
  let F : ℂ→ℂ := extendFrom upperHalfPlaneSet (D.abelianBilinearPrimitive i)
  have hder : ∀z∈upperHalfPlaneSet,HasDerivAt F (D.abelianBilinearProduct i z) z := by
    intro z hz
    apply (D.hasDerivAt_abelianBilinearPrimitive i hz).congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact extendFrom_extends
      (fun z hz=>(D.hasDerivAt_abelianBilinearPrimitive i hz).continuousAt.continuousWithinAt) w hw
  exact Cantor.InverseSpectral.hasDerivAt_real_boundary_of_tendsto_derivative
    (D.continuousOn_abelianBilinearExtension i) hder (D.tendsto_abelianBilinearProduct_boundary i hx)

theorem hasDerivAt_abelianBilinearBoundary_gap_im (i : ℕ) (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    HasDerivAt (fun t : ℝ=>(D.abelianBilinearBoundary i t).im)
      (-D.criticalGapSign j*D.finiteSlitBase j*x^i*
        schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x) x := by
  have hno := D.abelianPrevertex_ne_gap j hx
  have hder := D.hasDerivAt_abelianBilinearBoundary i hno
  have hlim := (Complex.continuous_im.tendsto _).comp (D.tendsto_abelianBilinearProduct_boundary i hno)
  have hvalue : (D.abelianBilinearBoundaryIntegrand i x).im=
      -D.criticalGapSign j*D.finiteSlitBase j*x^i*
        schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x :=
    tendsto_nhds_unique hlim (D.tendsto_abelianBilinearProduct_gap_im i j hx)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hder
  simpa only [Complex.imCLM_apply,hvalue,Function.comp_def] using! him

theorem hasDerivAt_abelianBilinearBoundary_node_im (i : Fin N) (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ=>(D.abelianBilinearBoundary i.val (D.node j t)).im)
      (-D.criticalGapSign j*D.finiteSlitBase j*D.momentDensity i j theta) theta := by
  have hder := (D.hasDerivAt_abelianBilinearBoundary_gap_im i.val j
    (D.node_mem_Ioo_of_angle j htheta.1 htheta.2)).comp theta (D.hasDerivAt_node j theta)
  convert hder using 1
  · rfl
  · change -D.criticalGapSign j*D.finiteSlitBase j*
        ((D.node j theta)^i.val*D.branchWeight j theta)=_
    linear_combination (-D.criticalGapSign j*D.finiteSlitBase j*(D.node j theta)^i.val)*
      (D.abelianSCDensity_node_pullback j htheta).symm

theorem momentDensity_reflection (i j : Fin N) (theta : ℝ) :
    D.momentDensity i j (2*Real.pi-theta)=D.momentDensity i j theta := by
  simp [momentDensity,node,branchWeight,branchDenominator,Real.cos_two_pi_sub]

theorem momentDensity_half_period (i j : Fin N) :
    (∫theta in (0:ℝ)..Real.pi,D.momentDensity i j theta)=D.periodMatrix i j/2 := by
  have hsym : (∫theta in (0:ℝ)..Real.pi,D.momentDensity i j theta)=
      ∫theta in Real.pi..(2*Real.pi),D.momentDensity i j theta := by
    have h := intervalIntegral.integral_comp_sub_left (D.momentDensity i j) (2*Real.pi)
      (a:=0) (b:=Real.pi)
    simp only [D.momentDensity_reflection,sub_zero] at h
    convert h using 1 <;> congr 1 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((D.continuous_momentDensity i j).intervalIntegrable (μ:=volume) 0 Real.pi)
    ((D.continuous_momentDensity i j).intervalIntegrable (μ:=volume) Real.pi (2*Real.pi))
  rw [←hsym,←D.periodMatrix_apply] at hsplit
  linarith

theorem abelianBilinear_gap_period (i j : Fin N) :
    (D.abelianBilinearBoundary i.val (D.right j)).im-
      (D.abelianBilinearBoundary i.val (D.left j)).im=
        -(D.criticalGapSign j*D.finiteSlitBase j)*D.periodMatrix i j/2 := by
  have hc : Continuous (fun t : ℝ=>(D.abelianBilinearBoundary i.val (D.node j t)).im) :=
    Complex.continuous_im.comp ((D.continuous_abelianBilinearBoundary i.val).comp (D.continuous_node j))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hc.continuousOn
    (fun theta ht=>D.hasDerivAt_abelianBilinearBoundary_node_im i j ht)
    ((continuous_const.mul (D.continuous_momentDensity i j)).intervalIntegrable 0 Real.pi)
  rw [D.node_zero,D.node_pi,intervalIntegral.integral_const_mul,D.momentDensity_half_period] at hftc
  linear_combination -hftc

#print axioms tendsto_abelianBilinearProduct_boundary
#print axioms hasDerivAt_abelianBilinearBoundary
#print axioms hasDerivAt_abelianBilinearBoundary_gap_im
#print axioms hasDerivAt_abelianBilinearBoundary_node_im
#print axioms momentDensity_reflection
#print axioms momentDensity_half_period
#print axioms abelianBilinear_gap_period

end Cantor.InverseSpectral.Realization.FiniteGapData
