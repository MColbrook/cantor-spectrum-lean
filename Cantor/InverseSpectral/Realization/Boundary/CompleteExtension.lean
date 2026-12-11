module

public import Cantor.InverseSpectral.Realization.Boundary.SpectralDerivative
public import Cantor.InverseSpectral.Realization.Boundary.HarmonicContinuation
public import Cantor.InverseSpectral.Realization.Boundary.SpectralRealOrder
public import Cantor.InverseSpectral.PrimitiveHeightBoundary

/-! # Constructed full complex boundary limits and the actual closed-half-plane map

At original spectral points the proved actual derivative bound and the
proved integrable-height primitive theorem construct full upper-half-plane
limits. At every other real point the actual Denjoy harmonic Martin
function constructs a matching analytic continuation. Canonical extendFrom
therefore gives a genuinely continuous closed-half-plane spectral map,
whose real boundary imaginary part is exactly the actual Martin function.
No boundary-continuity or endpoint-limit hypothesis is added.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

def spectralLimitExtension (Theta : ℂ→ℂ) : ℂ→ℂ := extendFrom upperHalfPlaneSet Theta

theorem spectralLimitExtension_eq {Theta : ℂ→ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet) {z : ℂ} (hz : 0<z.im) :
    spectralLimitExtension Theta z=Theta z :=
  extendFrom_extends (fun _ hw => (hTheta.differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hw)).continuousAt.continuousWithinAt) z hz

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
  (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv

theorem exists_actual_spectral_limit_at_real (x : ℝ) :
    ∃v : ℂ,Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 v) := by
  by_cases hx : x∈E
  · obtain ⟨alpha,halpha,_,hbound⟩ := exists_actual_spectral_derivative_boundary_bound
      hE hmin hU enum D labels ha hb hG hk hk1 hden hs hTheta hconv
    obtain ⟨C,hC,hbd⟩ := hbound x hx
    exact exists_tendsto_primitive_boundary_of_im_power_bound
      (fun z hz => (hTheta.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt)
      hC halpha (by norm_num : (0:ℝ)<1/16) hbd
  · have hxK : (x:ℂ)∈(realCarrier E)ᶜ := fun h => hx h.2
    obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (isClosed_realCarrier hE).isOpen_compl (x:ℂ) hxK
    have hM := (harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU).mono hball
    obtain ⟨A,hA,hmatch,_⟩ := exists_analytic_continuation_of_harmonic_imaginary hTheta hR hM
      (fun z hz => (infiniteMartin_eq_im_spectral_limit enum D labels ha hb hG hs hconv hz.2).symm)
    refine ⟨A (x:ℂ),?_⟩
    have hlim : Tendsto A (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (A (x:ℂ))) :=
      ((hA (x:ℂ) (mem_ball_self hR)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    have hev : ∀ᶠz : ℂ in 𝓝 (x:ℂ),z∈ball (x:ℂ) R := ball_mem_nhds _ hR
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzh
    exact hmatch ⟨hz,hzh⟩

theorem tendsto_actual_spectralLimitExtension_real (x : ℝ) :
    Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (spectralLimitExtension Theta (x:ℂ))) := by
  obtain ⟨v,hv⟩ := exists_actual_spectral_limit_at_real enum D labels ha hb hG hE hmin hU hk hk1 hden
    hs hTheta hconv x
  have heq : spectralLimitExtension Theta (x:ℂ)=v := by
    apply extendFrom_eq _ hv
    rw [Complex.closure_setOfPred_lt_im]
    simp
  simpa only [heq] using hv

theorem continuousOn_actual_spectralLimitExtension :
    ContinuousOn (spectralLimitExtension Theta) {z : ℂ|0≤z.im} := by
  apply continuousOn_extendFrom
  · intro z hz
    rwa [Complex.closure_setOfPred_lt_im]
  · intro z hz
    by_cases hzH : 0<z.im
    · exact ⟨Theta z,(hTheta.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hzH)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have hzim : z.im=0 := le_antisymm (not_lt.mp hzH) hz
      have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [heq]
      exact exists_actual_spectral_limit_at_real enum D labels ha hb hG hE hmin hU hk hk1 hden
        hs hTheta hconv z.re

theorem actual_spectralLimitExtension_real_im (x : ℝ) :
    (spectralLimitExtension Theta (x:ℂ)).im=infiniteMartin D (x:ℂ) := by
  have hM : Tendsto (infiniteMartin D) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (infiniteMartin D (x:ℂ))) :=
    ((continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have him : Tendsto (fun z => (Theta z).im) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (infiniteMartin D (x:ℂ))) := by
    apply hM.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact infiniteMartin_eq_im_spectral_limit enum D labels ha hb hG hs hconv hz
  have hT := (tendsto_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden
    hs hTheta hconv x).im
  exact tendsto_nhds_unique (by simpa only [RCLike.im_eq_complex_im] using! hT) him

theorem monotone_actual_spectralLimitExtension_real :
    Monotone (fun x : ℝ => (spectralLimitExtension Theta (x:ℂ)).re) :=
  monotone_spectral_real_boundary
    (fun _ hy => monotone_spectral_limit_re_horizontal (fun n => D (s n)) hconv hy)
    (tendsto_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv)

#print axioms exists_actual_spectral_limit_at_real
#print axioms tendsto_actual_spectralLimitExtension_real
#print axioms continuousOn_actual_spectralLimitExtension
#print axioms actual_spectralLimitExtension_real_im
#print axioms monotone_actual_spectralLimitExtension_real

end Cantor.InverseSpectral.Realization.Boundary

#print axioms Cantor.InverseSpectral.Realization.Boundary.spectralLimitExtension_eq
