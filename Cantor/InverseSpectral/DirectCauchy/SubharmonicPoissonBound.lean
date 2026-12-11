module

public import Cantor.InverseSpectral.DirectCauchy.UpperSubharmonicComparison
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Value
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # A genuine bounded subharmonic function lies below its boundary Poisson integral

The boundary datum is the literal continuous real trace. Its genuine
weighted Lebesgue measure constructs a nonnegative harmonic Poisson
extension, with proved boundary limits. The upper-half-plane comparison
then gives the inequality without a supplied Poisson-majorization premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open scoped Topology

theorem bounded_continuous_subharmonic_le_poisson {u : ℂ→ℝ} {M : ℝ}
    (huc : ContinuousOn u {z : ℂ|0≤z.im}) (hu : SubharmonicOn u upperHalfPlaneSet)
    (hu0 : ∀z : ℂ,0≤z.im → 0≤u z) (hub : ∀z : ℂ,0≤z.im → u z≤M)
    {p : ℂ} (hp : p∈upperHalfPlaneSet) :
    u p≤∫t : ℝ,upperHalfPlanePoissonKernel p t*u (t:ℂ) := by
  let f : ℝ→ℝ := fun t => u (t:ℂ)
  have hfc : Continuous f := huc.comp_continuous continuous_ofReal (by intro t;simp)
  have hf0 (t : ℝ) : 0≤f t := hu0 (t:ℂ) (by simp)
  have hfb (t : ℝ) : |f t|≤M := by
    rw [abs_of_nonneg (hf0 t)]
    exact hub (t:ℂ) (by simp)
  let rho : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (f t))
  let V : ℂ→ℝ := upperHalfPlanePoissonIntegral rho
  have hrep (z : ℂ) : V z=∫t : ℝ,upperHalfPlanePoissonKernel z t*f t := by
    change upperHalfPlanePoissonIntegral rho z=_
    rw [upperHalfPlanePoissonIntegral_def]
    change (∫t : ℝ,upperHalfPlanePoissonKernel z t∂volume.withDensity (fun t => ENNReal.ofReal (f t)))=_
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hfc.measurable.aemeasurable
        (Eventually.of_forall hf0)]
    simp only [smul_eq_mul]
    exact integral_congr_ae (Eventually.of_forall (fun t => mul_comm _ _))
  have hV : HarmonicOnNhd V upperHalfPlaneSet := harmonicOnNhd_upperHalfPlanePoissonIntegral rho
  have hV0 (z : ℂ) (hz : z∈upperHalfPlaneSet) : 0≤V z :=
    upperHalfPlanePoissonIntegral_nonneg rho hz.le
  have htrace (x e : ℝ) (he : 0<e) :
      ∀ᶠz in 𝓝[upperHalfPlaneSet] (x:ℂ),u z≤V z+e := by
    have hux : Tendsto u (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (f x)) :=
      (huc (x:ℂ) (by simp)).mono (by intro z hz;change 0≤z.im;exact hz.le)
    have hT := tendsto_integral_upperHalfPlanePoissonKernel_mul (x₀:=x)
      hfc.aestronglyMeasurable hfb hfc.continuousAt
    have hVT : Tendsto V (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (f x)) :=
      hT.congr' (Eventually.of_forall (fun z => (hrep z).symm))
    have hdiff : Tendsto (fun z => u z-V z) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (0:ℝ)) := by
      simpa only [sub_self] using hux.sub hVT
    filter_upwards [(tendsto_order.mp hdiff).2 e he] with z hz
    linarith
  have ht := bounded_subharmonic_upperHalfPlane_comparison hu (fun z hz => hub z hz.le) hV hV0 htrace p hp
  rw [hrep p] at ht
  exact ht

#print axioms bounded_continuous_subharmonic_le_poisson

end Cantor.InverseSpectral.DirectCauchy
