module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicConjugate
public import Cantor.InverseSpectral.DirectCauchy.NTMaximum.OriginalContraction

/-! # The literal folded Poisson bound and the genuine vertical-trace maximum

Actual upper/lower slice inequalities are joined using complex reflection
and total Poisson mass one. The homogeneous carrier contraction and its
proved iteration then give a maximum principle from only almost-everywhere
vertical zero traces. No full-boundary or Poisson-estimate premise remains
in the original-hypothesis conclusion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ComplexConjugate

theorem upperFold_eq_self_of_im_nonneg {z : ℂ} (hz : 0≤z.im) : upperFold z=z := by
  apply Complex.ext
  · rfl
  · exact abs_of_nonneg hz

theorem upperFold_eq_conj_of_im_nonpos {z : ℂ} (hz : z.im≤0) : upperFold z=conj z := by
  apply Complex.ext
  · rfl
  · exact abs_of_nonpos hz

theorem bounded_subharmonic_folded_poisson_of_vertical_zero {K : Set ℝ} (hK : IsClosed K)
    {u : ℂ→ℝ} {M : ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hu0 : ∀z∈(realCarrier K)ᶜ,0≤u z) (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (hplus : ∀ᵐ(t : ℝ) ∂volume.restrict K,
      Tendsto (fun eta : ℝ => u ((t:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0))
    (hminus : ∀ᵐ(t : ℝ) ∂volume.restrict K,
      Tendsto (fun eta : ℝ => u ((t:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0)) :
    ∀z : ℂ,z.im≠0 → u z≤M*(1-(∫t in K,upperHalfPlanePoissonKernel (upperFold z) t)) := by
  intro z hz
  have hcomp : u z≤M*(∫t in Kᶜ,upperHalfPlanePoissonKernel (upperFold z) t) := by
    by_cases hpos : 0<z.im
    · have h := bounded_subharmonic_upper_poisson_of_vertical_zero hK hu hu0 hub hplus (p:=z) hpos
      simpa only [upperFold_eq_self_of_im_nonneg hpos.le] using h
    · have hneg : z.im<0 := lt_of_le_of_ne (le_of_not_gt hpos) hz
      have h := bounded_subharmonic_lower_poisson_of_vertical_zero hK hu hu0 hub hminus hneg
      simpa only [upperFold_eq_conj_of_im_nonpos hneg.le] using h
  have hp : 0<(upperFold z).im := abs_pos.mpr hz
  have hk : Integrable (upperHalfPlanePoissonKernel (upperFold z)) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _
  have hsum := integral_add_compl hK.measurableSet hk
  rw [integral_upperHalfPlanePoissonKernel hp] at hsum
  have heq : (∫t in Kᶜ,upperHalfPlanePoissonKernel (upperFold z) t)=
      1-(∫t in K,upperHalfPlanePoissonKernel (upperFold z) t) := by linarith
  rw [heq] at hcomp
  exact hcomp

theorem actual_original_nonnegative_subharmonic_vertical_maximum {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {u : ℂ→ℝ} {M : ℝ} (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    (hu0 : ∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤u z)
    (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (hplus : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u ((t:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0))
    (hminus : ∀ᵐ(t : ℝ) ∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u ((t:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0)) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p≤0 := by
  obtain ⟨nu,hnu⟩ := exists_actual_homogeneous_harmonic_measure hE hmin hU hk hden
  apply actual_original_subharmonic_le_zero_of_poisson_bounds hE hmin hU hk hden nu hnu hu hub
  intro B hB hbound
  exact bounded_subharmonic_folded_poisson_of_vertical_zero (isClosed_compactSpectrum hE hmin)
    hu hu0 hbound hplus hminus

#print axioms upperFold_eq_self_of_im_nonneg
#print axioms upperFold_eq_conj_of_im_nonpos
#print axioms bounded_subharmonic_folded_poisson_of_vertical_zero
#print axioms actual_original_nonnegative_subharmonic_vertical_maximum

end Cantor.InverseSpectral.DirectCauchy
