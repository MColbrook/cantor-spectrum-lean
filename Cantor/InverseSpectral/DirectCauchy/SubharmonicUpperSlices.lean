module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicPoissonBound
public import Cantor.InverseSpectral.DirectCauchy.SubharmonicIsometry
public import Cantor.InverseSpectral.Realization.Boundary.Contraction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual upper-half-plane Poisson control from almost-everywhere vertical traces

Positive horizontal shifts have literal continuous real traces and the
proved subharmonic Poisson bound. Dominated convergence removes the shift:
the carrier trace tends to zero almost everywhere and each gap trace
converges by interior continuity. The resulting Poisson complement bound
therefore needs only vertical limits, with no full boundary-limit premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem shift_up_mem_compl_realCarrier (K : Set ℝ) {eta : ℝ} (heta : 0<eta)
    {z : ℂ} (hz : 0≤z.im) : z+(eta:ℂ)*I∈(realCarrier K)ᶜ := by
  intro h
  have hi : (z+(eta:ℂ)*I).im=0 := h.1
  simp only [add_im,mul_I_im,ofReal_re] at hi
  linarith

theorem subharmonic_upper_shift_poisson {K : Set ℝ} {u : ℂ→ℝ} {M : ℝ}
    (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hu0 : ∀z∈(realCarrier K)ᶜ,0≤u z) (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    {eta : ℝ} (heta : 0<eta) {p : ℂ} (hp : p∈upperHalfPlaneSet) :
    u (p+(eta:ℂ)*I)≤∫t : ℝ,upperHalfPlanePoissonKernel p t*u ((t:ℂ)+(eta:ℂ)*I) := by
  have hs : SubharmonicOn (fun z => u (z+(eta:ℂ)*I)) upperHalfPlaneSet :=
    (subharmonicOn_comp_add_right hu ((eta:ℂ)*I)).mono
      (fun z hz => shift_up_mem_compl_realCarrier K heta hz.le)
  have hc : ContinuousOn (fun z => u (z+(eta:ℂ)*I)) {z : ℂ|0≤z.im} :=
    hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      (fun z hz => shift_up_mem_compl_realCarrier K heta hz)
  exact bounded_continuous_subharmonic_le_poisson hc hs
    (fun z hz => hu0 _ (shift_up_mem_compl_realCarrier K heta hz))
    (fun z hz => hub _ (shift_up_mem_compl_realCarrier K heta hz)) hp

theorem bounded_subharmonic_upper_poisson_of_vertical_zero {K : Set ℝ} (hK : IsClosed K)
    {u : ℂ→ℝ} {M : ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hu0 : ∀z∈(realCarrier K)ᶜ,0≤u z) (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (htrace : ∀ᵐ(t : ℝ) ∂volume.restrict K,
      Tendsto (fun eta : ℝ => u ((t:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0))
    {p : ℂ} (hp : p∈upperHalfPlaneSet) :
    u p≤M*(∫t in Kᶜ,upperHalfPlanePoissonKernel p t) := by
  have hO : IsOpen (realCarrier K)ᶜ := (isClosed_realCarrier hK).isOpen_compl
  have hpO : p∈(realCarrier K)ᶜ := by intro h;exact (ne_of_gt hp) h.1
  have hM : 0≤M := (hu0 p hpO).trans (hub p hpO)
  have hk : Integrable (upperHalfPlanePoissonKernel p) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel p
  let g : ℝ→ℝ := Kᶜ.indicator (fun t => u (t:ℂ))
  have hFm : ∀ᶠeta : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun t : ℝ => upperHalfPlanePoissonKernel p t*u ((t:ℂ)+(eta:ℂ)*I)) := by
    filter_upwards [self_mem_nhdsWithin] with eta heta
    have hc : Continuous (fun t : ℝ => u ((t:ℂ)+(eta:ℂ)*I)) :=
      hu.continuousOn.comp_continuous (continuous_ofReal.add continuous_const)
        (fun t => shift_up_mem_compl_realCarrier K heta (by simp))
    exact (measurable_upperHalfPlanePoissonKernel p).aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hFb : ∀ᶠeta : ℝ in 𝓝[>] 0,∀ᵐt : ℝ,
      ‖upperHalfPlanePoissonKernel p t*u ((t:ℂ)+(eta:ℂ)*I)‖≤M*upperHalfPlanePoissonKernel p t := by
    filter_upwards [self_mem_nhdsWithin] with eta heta
    exact Eventually.of_forall (fun t => by
      have ht := shift_up_mem_compl_realCarrier K heta (z:=(t:ℂ)) (by simp)
      have hP := upperHalfPlanePoissonKernel_nonneg hp.le t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hP (hu0 _ ht))]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hub _ ht) hP)
  have hglobal := (ae_restrict_iff' hK.measurableSet).mp htrace
  have hFlim : ∀ᵐt : ℝ,Tendsto
      (fun eta : ℝ => upperHalfPlanePoissonKernel p t*u ((t:ℂ)+(eta:ℂ)*I))
      (𝓝[>] 0) (𝓝 (upperHalfPlanePoissonKernel p t*g t)) := by
    filter_upwards [hglobal] with t ht
    by_cases htK : t∈K
    · have hg : g t=0 := indicator_of_notMem (show t∉Kᶜ from fun h => h htK) _
      rw [hg,mul_zero]
      simpa only [mul_zero] using (ht htK).const_mul (upperHalfPlanePoissonKernel p t)
    · have htO : (t:ℂ)∈(realCarrier K)ᶜ := by intro h;exact htK h.2
      have hct : ContinuousAt u (t:ℂ) := hu.continuousOn.continuousAt (hO.mem_nhds htO)
      have hmap : Tendsto (fun eta : ℝ => (t:ℂ)+(eta:ℂ)*I) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
        have hc : Continuous (fun eta : ℝ => (t:ℂ)+(eta:ℂ)*I) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        simpa only [ofReal_zero,zero_mul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hg : g t=u (t:ℂ) := indicator_of_mem htK _
      rw [hg]
      exact (hct.tendsto.comp hmap).const_mul _
  have hRi := tendsto_integral_filter_of_dominated_convergence
    (fun t => M*upperHalfPlanePoissonKernel p t) hFm hFb (hk.const_mul M) hFlim
  have hLc : ContinuousAt u p := hu.continuousOn.continuousAt (hO.mem_nhds hpO)
  have hLp : Tendsto (fun eta : ℝ => u (p+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 (u p)) := by
    have hc : Continuous (fun eta : ℝ => p+(eta:ℂ)*I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    apply hLc.tendsto.comp
    simpa only [ofReal_zero,zero_mul,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hupper : u p≤∫t : ℝ,upperHalfPlanePoissonKernel p t*g t := by
    apply le_of_tendsto_of_tendsto hLp hRi
    filter_upwards [self_mem_nhdsWithin] with eta heta
    exact subharmonic_upper_shift_poisson hu hu0 hub heta hp
  have hbd : Integrable (fun t => M*(Kᶜ.indicator (upperHalfPlanePoissonKernel p) t)) :=
    (hk.indicator hK.measurableSet.compl).const_mul M
  have hnorm := norm_integral_le_of_norm_le (f:=fun t => upperHalfPlanePoissonKernel p t*g t)
    hbd (Eventually.of_forall (fun t => by
    by_cases htK : t∈K
    · simp only [g,indicator_of_notMem (show t∉Kᶜ from fun h => h htK),mul_zero,norm_zero,le_refl]
    · have htO : (t:ℂ)∈(realCarrier K)ᶜ := by intro h;exact htK h.2
      have hP := upperHalfPlanePoissonKernel_nonneg hp.le t
      rw [show g t=u (t:ℂ) from indicator_of_mem htK _,indicator_of_mem htK,
        Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hP (hu0 _ htO))]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hub _ htO) hP))
  calc
    u p≤∫t : ℝ,upperHalfPlanePoissonKernel p t*g t := hupper
    _≤‖∫t : ℝ,upperHalfPlanePoissonKernel p t*g t‖ := by simpa only [Real.norm_eq_abs] using le_abs_self _
    _≤∫t : ℝ,M*(Kᶜ.indicator (upperHalfPlanePoissonKernel p) t) := hnorm
    _=M*(∫t in Kᶜ,upperHalfPlanePoissonKernel p t) := by
      rw [integral_const_mul,integral_indicator hK.measurableSet.compl]

#print axioms shift_up_mem_compl_realCarrier
#print axioms subharmonic_upper_shift_poisson
#print axioms bounded_subharmonic_upper_poisson_of_vertical_zero

end Cantor.InverseSpectral.DirectCauchy
