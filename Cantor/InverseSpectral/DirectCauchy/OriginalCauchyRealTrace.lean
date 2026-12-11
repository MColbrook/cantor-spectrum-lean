module

public import Cantor.InverseSpectral.DirectCauchy.GreenBoundaryRealTrace

/-! # The real Cauchy boundary trace for the actual original Green function

The actual Green/Cauchy identity discharges the differential-identification
premise. Genuine continuity and zero carrier values discharge the boundary
premises. Local trace integrability and actual convergence of slice
integrals remain explicit supporting inputs for the Hardy theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem original_cauchy_real_trace_zero_of_slice_convergence {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    {f : ℝ→ℂ} (hf : LocallyIntegrable (fun x : ℝ => -(f x).re) volume)
    (hconv : ∀a b : ℝ,Tendsto
      (fun eta : ℝ => ∫x in a..b,-(resolventTransform (compactCauchyMeasure mu)
        ((x:ℂ)+(eta:ℂ)*I)).re) (𝓝[>] 0) (𝓝 (∫x in a..b,-(f x).re))) :
    ∀ᵐ(x : ℝ) ∂volume.restrict (compactSpectrum E),(f x).re=0 := by
  have hgh := (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).mono
    (show upperHalfPlaneSet⊆(realCarrier (compactSpectrum E))ᶜ from
      fun z hz hcarrier => hz.ne' hcarrier.1)
  apply green_real_trace_zero_on_carrier (isClosed_compactSpectrum hE hmin).measurableSet
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden) hgh
    (fun x hx => originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin ⟨by simp,hx⟩) hf
  intro a b
  apply (hconv a b).congr'
  filter_upwards [self_mem_nhdsWithin] with eta heta
  have heq : (fun x : ℝ => -(resolventTransform (compactCauchyMeasure mu) ((x:ℂ)+(eta:ℂ)*I)).re)=
      (fun x : ℝ => -(complexGreenDifferential (originalKelvinGreen D) ((x:ℂ)+(eta:ℂ)*I)).re) := by
    funext x
    rw [complexGreenDifferential_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden hmu]
    intro hcarrier
    have hpos : 0<((x:ℂ)+(eta:ℂ)*I).im := by simpa using heta
    exact hpos.ne' hcarrier.1
  exact congrArg (fun v : ℝ→ℝ => ∫x in a..b,v x) heq

#print axioms original_cauchy_real_trace_zero_of_slice_convergence

end Cantor.InverseSpectral.DirectCauchy
