module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicPoissonBound
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.FiniteMeasureTrace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Bounds

/-! # Exact Poisson reproduction for actual bounded positive harmonic translates

Applying the proved bounded subharmonic comparison to u and M-u proves
the equality. No boundary representation or semigroup premise is inserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem bounded_nonnegative_harmonic_eq_poisson {u : ℂ→ℝ} {M : ℝ}
    (huc : ContinuousOn u {z : ℂ|0≤z.im})
    (hH : HarmonicOnNhd u upperHalfPlaneSet)
    (hu0 : ∀z : ℂ,0≤z.im → 0≤u z)
    (hub : ∀z : ℂ,0≤z.im → u z≤M)
    {p : ℂ} (hp : p∈upperHalfPlaneSet) :
    u p=∫t : ℝ,upperHalfPlanePoissonKernel p t*u (t:ℂ) := by
  have hup := bounded_continuous_subharmonic_le_poisson huc hH.subharmonicOn hu0 hub hp
  have hcompH : HarmonicOnNhd (fun z => M-u z) upperHalfPlaneSet :=
    (harmonicOnNhd_const M).sub hH
  have hdown := bounded_continuous_subharmonic_le_poisson (u:=fun z => M-u z) (M:=M)
    (continuousOn_const.sub huc)
    hcompH.subharmonicOn (fun z hz => sub_nonneg.mpr (hub z hz))
    (fun z hz => by change M-u z≤M;linarith [hu0 z hz]) hp
  have hdatum : Continuous (fun t : ℝ => u (t:ℂ)) :=
    huc.comp_continuous continuous_ofReal (by intro t;simp)
  have hk := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel p
  have hi : Integrable (fun t : ℝ => upperHalfPlanePoissonKernel p t*u (t:ℂ)) volume :=
    hk.mul_bdd hdatum.aestronglyMeasurable (Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu0 (t:ℂ) (by simp))]
      exact hub (t:ℂ) (by simp)))
  have heq : (∫t : ℝ,upperHalfPlanePoissonKernel p t*(M-u (t:ℂ)))=
      M-(∫t : ℝ,upperHalfPlanePoissonKernel p t*u (t:ℂ)) := by
    simp_rw [mul_sub]
    rw [integral_sub (hk.mul_const M) hi,integral_mul_const,integral_upperHalfPlanePoissonKernel hp]
    simp
  rw [heq] at hdown
  exact le_antisymm hup (by linarith)

#print axioms bounded_nonnegative_harmonic_eq_poisson

end Cantor.InverseSpectral.DirectCauchy
