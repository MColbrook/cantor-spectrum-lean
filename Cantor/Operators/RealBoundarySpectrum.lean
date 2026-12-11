module

public import Cantor.Operators.SpectralACDensity
public import Cantor.Operators.ScalarResolventDisk
public import Cantor.TensorSpectrum.SpectralSupport
public import TauCeti.Analysis.Complex.Pick.Boundary

/-!
# Actual spectral gaps from real boundary Green functions

Canonical Tau Ceti's proved Stieltjes--Perron theorem annihilates the finite
Nevanlinna measure on a rectangle with real boundary values. The actual
weighted measure is identified with the canonical PVM diagonal by uniqueness.
Closed projection kernels extend nullity from genuine compact forcing to all
L² vectors, and actual PVM support then gives an actual resolvent gap.

Reuse: Tau Ceti contributors, Apache-2.0, exact revision recorded in
ATTRIBUTION.md. The dense-kernel step follows the coordinator's DenseAC proof.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction Topology InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralPVM_diag_Icc_eq_zero_of_real_boundary
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H) {F : ℂ → ℂ}
    (hvalue : ∀ z∈UpperHalfPlane.upperHalfPlaneSet, F z=-⟪v,A.resolvent z v⟫_ℂ)
    {a b d : ℝ} (hab : a<b) (hd : 0<d)
    (hcont : ContinuousOn (fun z => (F z).im) (Icc a b ×ℂ Icc 0 d))
    (hzero : ∀ t∈Icc a b, (F (t:ℂ)).im=0) :
    (A.spectralPVM hA).diag v (Icc a b)=0 := by
  let mu := (A.spectralPVM hA).diag v
  have heq : ∀ z∈UpperHalfPlane.upperHalfPlaneSet, F z=resolventTransform mu z := by
    intro z hz
    exact (hvalue z hz).trans (hA.neg_inner_resolvent_apply_eq_resolventTransform
      (hA.mem_resolventSet_of_im_ne_zero (ne_of_gt hz)) v)
  have hhol : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet :=
    (analyticOnNhd_resolventTransform_setOf_im_pos (μ := mu)).differentiableOn.congr heq
  have him : ∀ z∈UpperHalfPlane.upperHalfPlaneSet, 0≤(F z).im := by
    intro z hz
    rw [heq z hz]
    by_cases hmu : mu=0
    · simp [hmu,resolventTransform_apply]
    · exact (im_resolventTransform_pos (μ := mu) hmu hz).le
  obtain ⟨rho,beta,hrho,hbeta,hrep⟩ := exists_isFiniteMeasure_eq_nevanlinnaKernel_add hhol him
  let : IsFiniteMeasure rho := hrho
  have hrho0 : rho (Icc a b)=0 :=
    measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep hab hd hcont hzero
  let nu := rho.withDensity (fun t : ℝ => ENNReal.ofReal (1+t^2))
  have hnu0 : nu (Icc a b)=0 := (withDensity_absolutelyContinuous _ _) hrho0
  have hmass : (∫⁻ t : ℝ, ENNReal.ofReal (1+t^2)⁻¹ ∂nu)<∞ := by
    rw [Measure.lintegral_inv_one_add_sq_withDensity]
    exact measure_lt_top _ _
  have hrepnu : ∀ z∈UpperHalfPlane.upperHalfPlaneSet,
      -⟪v,A.resolvent z v⟫_ℂ=(F I).re+(beta:ℂ)*z+∫ t, subtractedResolventKernel z t ∂nu := by
    intro z hz
    rw [← hvalue z hz,Measure.integral_subtractedResolventKernel_withDensity _ (ne_of_gt hz),hrep z hz]
    ring
  have hnu := hA.eq_spectralPVM_diag_of_eq_subtractedResolventKernel_add v hmass hrepnu
  rw [← hnu]
  exact hnu0

theorem spectralPVM_diag_eq_zero_of_dense_span (P : ProjValMeasure ℝ H)
    {S : Set H} (hS : (Submodule.span ℂ S).topologicalClosure=⊤)
    {B : Set ℝ} (hB : MeasurableSet B) (hzero : ∀ x∈S, P.diag x B=0) :
    ∀ x : H, P.diag x B=0 := by
  have hker : Submodule.span ℂ S≤(P.proj B hB).ker := by
    apply Submodule.span_le.mpr
    intro x hx
    exact (P.diag_apply_eq_zero_iff hB x).mp (hzero x hx)
  have hclosure : (Submodule.span ℂ S).topologicalClosure≤(P.proj B hB).ker :=
    (Submodule.span ℂ S).topologicalClosure_minimal hker (P.proj B hB).isClosed_ker
  intro x
  exact (P.diag_apply_eq_zero_iff hB x).mpr (hclosure (by rw [hS]; trivial))

theorem not_mem_schrodingerSpectrum_of_compact_forcing_real_boundary
    (V : ℝ →ᵇ ℝ) {E r : ℝ} (hr : 0<r)
    (hboundary : ∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f →
      ∀ fL : L2Space ℝ, fL =ᵐ[volume] f → ∃ (F : ℂ → ℂ) (d : ℝ), 0<d ∧
        (∀ z∈UpperHalfPlane.upperHalfPlaneSet,
          F z=-⟪fL,(schrodinger V).resolvent z fL⟫_ℂ) ∧
        ContinuousOn (fun z => (F z).im) (Icc (E-r) (E+r) ×ℂ Icc 0 d) ∧
        (∀ t∈Icc (E-r) (E+r), (F (t:ℂ)).im=0)) :
    E∉schrodingerSpectrum V := by
  let S : Set (L2Space ℝ) := {fL | ∃ f : ℝ → ℂ,
    Continuous f ∧ HasCompactSupport f ∧ fL =ᵐ[volume] f}
  have hDense : Dense S := Lp.dense_setOf_continuous_hasCompactSupport
    (p := 2) (μ := (volume:Measure ℝ)) (E := ℂ) ENNReal.ofNat_ne_top
  have hspan : (Submodule.span ℂ S).topologicalClosure=⊤ := by
    apply top_unique
    intro x _
    exact closure_mono Submodule.subset_span (hDense x)
  have hcompact : ∀ fL∈S,
      ((schrodinger V).spectralPVM (schrodinger_isSelfAdjoint ℝ V)).diag fL (Icc (E-r) (E+r))=0 := by
    rintro fL ⟨f,hf,hfs,hfae⟩
    obtain ⟨F,d,hd,hvalue,hcont,hzero⟩ := hboundary f hf hfs fL hfae
    exact spectralPVM_diag_Icc_eq_zero_of_real_boundary (schrodinger V)
      (schrodinger_isSelfAdjoint ℝ V) fL hvalue (by linarith) hd hcont hzero
  have hall := spectralPVM_diag_eq_zero_of_dense_span
    ((schrodinger V).spectralPVM (schrodinger_isSelfAdjoint ℝ V)) hspan measurableSet_Icc hcompact
  intro hE
  have hEc : E∈(schrodinger V).realSpectrum := by
    simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using hE
  obtain ⟨x,hx⟩ := (Cantor.TensorSpectrum.mem_realSpectrum_iff_diag_intervals
    (schrodinger_isSelfAdjoint ℝ V) E).mp hEc r hr
  exact (ne_of_gt hx) (measure_mono_null Ioo_subset_Icc_self (hall x))

end Cantor.Operators

#print axioms Cantor.Operators.spectralPVM_diag_Icc_eq_zero_of_real_boundary
#print axioms Cantor.Operators.spectralPVM_diag_eq_zero_of_dense_span
#print axioms Cantor.Operators.not_mem_schrodingerSpectrum_of_compact_forcing_real_boundary
