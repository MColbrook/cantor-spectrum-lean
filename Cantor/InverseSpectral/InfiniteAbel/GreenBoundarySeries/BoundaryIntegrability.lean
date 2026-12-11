module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.OriginalPoisson

/-! # Actual absolute integrability of the logarithmic boundary Poisson datum

The continuous regular-part formula supplies genuine measurability away
from its null real pole. The previously constructed logarithmic majorant
then proves actual absolute integrability, independently of any junk-value
convention for nonintegrable Bochner integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology ENNReal

theorem aestronglyMeasurable_logarithmic_boundary {u v : ℂ→ℝ} {p : ℝ}
    (hv : Continuous v)
    (hreg : ∀z : ℂ,z≠(p : ℂ) → u z=v z-Real.log ‖z-(p : ℂ)‖) :
    AEStronglyMeasurable (fun x : ℝ=>u (x : ℂ)) volume := by
  have hm : Measurable (fun x : ℝ=>v (x : ℂ)-Real.log ‖(x : ℂ)-(p : ℂ)‖) :=
    (hv.comp Complex.continuous_ofReal).measurable.sub
      (Real.measurable_log.comp (Complex.continuous_ofReal.sub continuous_const).norm.measurable)
  apply hm.aestronglyMeasurable.congr
  have hxpAE : ∀ᵐx : ℝ,x≠p := by rw [ae_iff];simp
  filter_upwards [hxpAE] with x hxp
  exact (hreg (x : ℂ) (fun heq=>hxp (Complex.ofReal_injective heq))).symm

theorem integrable_boundary_poisson_of_logarithmic_regular_part {u v : ℂ→ℝ} {p : ℝ}
    (hv : Continuous v)
    (hreg : ∀z : ℂ,z≠(p : ℂ) → u z=v z-Real.log ‖z-(p : ℂ)‖)
    (hu0 : ∀z,0≤u z) {R0 M : ℝ} (hext : ∀z : ℂ,R0≤‖z‖ → u z≤M)
    {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    Integrable (fun x : ℝ=>upperHalfPlanePoissonKernel z x*u (x : ℂ)) volume := by
  obtain ⟨C,R,hC,hR,hshift,hbound⟩ := exists_logarithmic_slice_bounds hv hreg hext
  have hm := (measurable_upperHalfPlanePoissonKernel z).aestronglyMeasurable.mul
    (aestronglyMeasurable_logarithmic_boundary hv hreg)
  apply (integrable_poisson_logarithmic_majorant hz C p hR.le).mono' hm
  have hxpAE : ∀ᵐx : ℝ,x≠p := by rw [ae_iff];simp
  filter_upwards [hxpAE] with x hxp
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le x),
    abs_of_nonneg (hu0 _)]
  have hb := hbound x 0 hxp (by norm_num)
  simp only [ofReal_zero,zero_mul,add_zero] at hb
  exact mul_le_mul_of_nonneg_left hb (upperHalfPlanePoissonKernel_nonneg hz.le x)

#print axioms aestronglyMeasurable_logarithmic_boundary
#print axioms integrable_boundary_poisson_of_logarithmic_regular_part

end Cantor.InverseSpectral.InfiniteAbel
