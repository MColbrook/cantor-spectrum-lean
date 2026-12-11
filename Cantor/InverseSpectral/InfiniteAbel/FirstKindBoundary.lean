module

public import Cantor.InverseSpectral.Realization.AbelianPrimitiveBoundary
public import Cantor.InverseSpectral.Realization.AbelianBoundary
public import Cantor.InverseSpectral.PrimitiveBoundaryDerivative
import all Mathlib.Basic.Complex.Basic

/-! # Genuine boundary values of the finite first-kind Abelian primitives

These are the actual wedge primitives of `z^i / sqrt(curve(z))`, without
the quasimomentum factor in the bilinear frequency calculation. The
integrable endpoint singularities construct every boundary value. On a
physical gap the boundary derivative is purely imaginary, so the real
part is constant. These facts are prerequisites for constructing actual
harmonic coordinates, not an assumption of infinite Jacobi inversion.

The endpoint estimate and boundary derivative transfer reuse the checked
`PrimitiveBoundary` and `PrimitiveBoundaryDerivative` developments, whose
canonical TauCeti provenance is recorded in those files.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_tendsto_firstKindPrimitive_boundary (i : ℕ) (x : ℝ) :
    ∃v : ℂ,Tendsto (D.abelianPrimitive i)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 v) := by
  let u : ℝ := ∑v with D.criticalPrevertex v=x,D.abelianExponent v
  have hu := D.abelianExponent_sum_mem x
  obtain ⟨C,hC,hSC⟩ := exists_norm_schwarzChristoffelIntegrand_le
    D.criticalPrevertex D.abelianExponent x
  let M : ℝ := ‖(x:ℂ)^i‖+1
  have hM : 0<M := by dsimp [M];positivity
  have hfactor : Tendsto (fun z : ℂ=>z^i)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((x:ℂ)^i)) :=
    (continuousAt_id.pow i).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠz : ℂ in 𝓝[upperHalfPlaneSet] (x:ℂ),‖z^i‖≤M :=
    (hfactor.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun z hz=>hz.le)
  obtain ⟨r1,hr1,hs1⟩ := Metric.mem_nhdsWithin_iff.mp hSC
  obtain ⟨r2,hr2,hs2⟩ := Metric.mem_nhdsWithin_iff.mp hev
  apply Cantor.InverseSpectral.exists_tendsto_primitive_boundary_of_power_bound
    (fun z hz=>D.hasDerivAt_abelianPrimitive i hz)
    (u:=u) (C:=M*C) (ρ₀:=min r1 r2) (by dsimp [u];linarith [hu.1]) hu.2
    (mul_pos hM hC) (by simp) (lt_min hr1 hr2)
  intro z hz
  have hz1 : z∈Metric.ball (x:ℂ) r1 := Metric.ball_subset_ball (min_le_left _ _) hz.1
  have hz2 : z∈Metric.ball (x:ℂ) r2 := Metric.ball_subset_ball (min_le_right _ _) hz.1
  have hzne : z≠(x:ℂ) := by intro heq;simpa [heq] using hz.2
  have hsc := hs1 ⟨hz1,hzne⟩
  have hfac := hs2 ⟨hz2,hz.2⟩
  change ‖D.inverseCurveRoot z‖≤C*dist z (x:ℂ)^u at hsc
  rw [abelianDifferential,norm_mul]
  calc
    _ ≤ M*(C*dist z (x:ℂ)^u) := mul_le_mul hfac hsc (norm_nonneg _) hM.le
    _ = _ := by ring

def firstKindBoundary (i : ℕ) (x : ℝ) : ℂ :=
  extendFrom upperHalfPlaneSet (D.abelianPrimitive i) (x:ℂ)

theorem tendsto_firstKindPrimitive_boundary (i : ℕ) (x : ℝ) :
    Tendsto (D.abelianPrimitive i) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.firstKindBoundary i x)) :=
  tendsto_extendFrom (D.exists_tendsto_firstKindPrimitive_boundary i x)

theorem continuousOn_firstKindExtension (i : ℕ) :
    ContinuousOn (extendFrom upperHalfPlaneSet (D.abelianPrimitive i))
      {z : ℂ|0≤z.im} := by
  apply continuousOn_extendFrom
  · intro z hz
    rwa [Complex.closure_setOfPred_lt_im]
  · intro z hz
    by_cases hzH : 0<z.im
    · exact ⟨D.abelianPrimitive i z,
        (D.hasDerivAt_abelianPrimitive i hzH).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have hzim : z.im=0 := le_antisymm (not_lt.mp hzH) hz
      have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [heq]
      exact D.exists_tendsto_firstKindPrimitive_boundary i z.re

theorem continuous_firstKindBoundary (i : ℕ) : Continuous (D.firstKindBoundary i) :=
  (D.continuousOn_firstKindExtension i).comp_continuous Complex.continuous_ofReal (by simp)

def firstKindBoundaryIntegrand (i : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^i*(Complex.exp
    (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)*
      (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ))

theorem tendsto_firstKindDifferential_boundary (i : ℕ) {x : ℝ}
    (hx : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    Tendsto (D.abelianDifferential i) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.firstKindBoundaryIntegrand i x)) :=
  ((continuousAt_id.pow i).tendsto.mono_left nhdsWithin_le_nhds).mul
    (D.tendsto_inverseCurveRoot_of_no_endpoint hx)

theorem hasDerivAt_firstKindBoundary (i : ℕ) {x : ℝ}
    (hx : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    HasDerivAt (D.firstKindBoundary i) (D.firstKindBoundaryIntegrand i x) x := by
  let F : ℂ→ℂ := extendFrom upperHalfPlaneSet (D.abelianPrimitive i)
  have hder : ∀z∈upperHalfPlaneSet,HasDerivAt F (D.abelianDifferential i z) z := by
    intro z hz
    apply (D.hasDerivAt_abelianPrimitive i hz).congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact extendFrom_extends
      (fun z hz=>(D.hasDerivAt_abelianPrimitive i hz).continuousAt.continuousWithinAt) w hw
  exact Cantor.InverseSpectral.hasDerivAt_real_boundary_of_tendsto_derivative
    (D.continuousOn_firstKindExtension i) hder (D.tendsto_firstKindDifferential_boundary i hx)

theorem firstKindBoundaryIntegrand_gap (i : ℕ) (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    D.firstKindBoundaryIntegrand i x=
      -I*(D.criticalGapSign j*x^i*
        schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℝ) := by
  rw [firstKindBoundaryIntegrand,D.exp_abelianEdgeAngle_gap j hx]
  push_cast
  ring

theorem hasDerivAt_firstKindBoundary_gap_re_zero (i : ℕ) (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    HasDerivAt (fun t : ℝ=>(D.firstKindBoundary i t).re) 0 x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (D.hasDerivAt_firstKindBoundary i (D.abelianPrevertex_ne_gap j hx))
  simpa only [Complex.reCLM_apply,Function.comp_def,D.firstKindBoundaryIntegrand_gap i j hx,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,sub_zero] using! h

theorem firstKindBoundary_re_eq_of_gap (i : ℕ) (j : Fin N) {p q : ℝ}
    (hpq : p≤q) (hp : D.left j≤p) (hq : q≤D.right j) :
    (D.firstKindBoundary i q).re=(D.firstKindBoundary i p).re := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (Complex.continuous_re.comp (D.continuous_firstKindBoundary i)).continuousOn
    (fun x hx=>D.hasDerivAt_firstKindBoundary_gap_re_zero i j
      ⟨hp.trans_lt hx.1,hx.2.trans_le hq⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0:ℝ)) volume p q)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero,Function.comp_def] using! hftc.symm)

#print axioms exists_tendsto_firstKindPrimitive_boundary
#print axioms tendsto_firstKindPrimitive_boundary
#print axioms continuousOn_firstKindExtension
#print axioms continuous_firstKindBoundary
#print axioms tendsto_firstKindDifferential_boundary
#print axioms hasDerivAt_firstKindBoundary
#print axioms firstKindBoundaryIntegrand_gap
#print axioms hasDerivAt_firstKindBoundary_gap_re_zero
#print axioms firstKindBoundary_re_eq_of_gap

end Cantor.InverseSpectral.Realization.FiniteGapData
