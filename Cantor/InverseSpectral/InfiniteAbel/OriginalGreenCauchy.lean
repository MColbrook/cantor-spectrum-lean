module

public import Cantor.InverseSpectral.InfiniteAbel.CompactGreenLogRepresentation
public import Cantor.InverseSpectral.InfiniteAbel.CauchyGapZeros

/-! # The actual original compact Green differential and its critical zeros

The proved actual logarithmic-potential identity and genuine compact
integral differentiation identify the Green differential with the actual
Cauchy transform of the actual harmonic probability measure. Its strict
imaginary sign excludes nonreal critical points. Charge-free real gaps
have at most one critical point and their complex-gradient zeros are
simple. No Cauchy or critical-point classification is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem fderiv_zero_iff_complexGreenDifferential_zero {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) : fderiv ℝ u z=0 ↔ complexGreenDifferential u z=0 := by
  constructor
  · intro hzero
    rw [complexGreenDifferential_eq_functional hu,hzero]
    exact map_zero _
  · intro hzero
    ext v
    have h := re_complexGreenDifferential_mul hu v
    rw [hzero,zero_mul,zero_re] at h
    change fderiv ℝ u z v=0
    linarith

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)

include ha hb hE hmin hU hk hk1 hden hmu

theorem complexGreenDifferential_originalKelvinGreen {z : ℂ}
    (hz : z∈(realCarrier (compactSpectrum E))ᶜ) :
    complexGreenDifferential (originalKelvinGreen D) z=resolventTransform (compactCauchyMeasure mu) z := by
  letI : IsProbabilityMeasure mu := hmu.1
  have hK := isCompact_compactSpectrum hE hmin
  have hData := hasFDerivAt_compactLogPotential hK mu hz
  have hΩ : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier hK.isClosed).isOpen_compl
  have hlocal : originalKelvinGreen D=ᶠ[𝓝 z] (fun w=>compactLogPotential (compactSpectrum E) mu w+
      originalGreenRegularPart D (-1) (-1)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    have h := compactLogPotential_eq_originalGreen enum D labels ha hb hE hmin hU hk hk1 hden hmu hw
    linarith
  have hconst := hData.1.add_const (originalGreenRegularPart D (-1) (-1))
  have hfd := hlocal.fderiv_eq.trans hconst.fderiv
  have hGdiff := (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden z hz).1.differentiableAt two_ne_zero
  rw [complexGreenDifferential_eq_functional hGdiff,hfd,← hData.1.fderiv,
    ← complexGreenDifferential_eq_functional hData.1.differentiableAt,
    complexGreenDifferential_compactLogPotential hK mu hz,
    ← resolventTransform_compactCauchyMeasure]

theorem originalKelvinGreen_critical_iff_cauchy_zero {z : ℂ}
    (hz : z∈(realCarrier (compactSpectrum E))ᶜ) :
    fderiv ℝ (originalKelvinGreen D) z=0 ↔ resolventTransform (compactCauchyMeasure mu) z=0 := by
  rw [fderiv_zero_iff_complexGreenDifferential_zero
    ((harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden z hz).1.differentiableAt two_ne_zero),
    complexGreenDifferential_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden hmu hz]

theorem originalKelvinGreen_critical_is_real {z : ℂ}
    (hz : z∈(realCarrier (compactSpectrum E))ᶜ) (hcrit : fderiv ℝ (originalKelvinGreen D) z=0) : z.im=0 := by
  letI : IsProbabilityMeasure mu := hmu.1
  haveI : IsFiniteMeasure (compactCauchyMeasure mu) := by dsimp only [compactCauchyMeasure];infer_instance
  have hmuN : mu≠0 := Measure.measure_univ_pos.mp (by simp)
  by_contra him
  exact resolventTransform_ne_zero_of_im_ne_zero (compactCauchyMeasure_ne_zero hmuN) him
    ((originalKelvinGreen_critical_iff_cauchy_zero enum D labels ha hb hE hmin hU hk hk1 hden hmu hz).mp hcrit)

theorem originalKelvinGreen_critical_unique_in_gap {a b x y : ℝ}
    (hgap : Disjoint (compactSpectrum E) (Ioo a b)) (hx : x∈Ioo a b) (hy : y∈Ioo a b)
    (hxcrit : fderiv ℝ (originalKelvinGreen D) (x : ℂ)=0)
    (hycrit : fderiv ℝ (originalKelvinGreen D) (y : ℂ)=0) : x=y := by
  letI : IsProbabilityMeasure mu := hmu.1
  haveI : IsFiniteMeasure (compactCauchyMeasure mu) := by dsimp only [compactCauchyMeasure];infer_instance
  have hmuN : mu≠0 := Measure.measure_univ_pos.mp (by simp)
  have hpΩ {t : ℝ} (ht : t∈Ioo a b) : (t : ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    exact Set.disjoint_left.mp hgap (by simpa only [ofReal_re] using h.2) ht
  exact eq_of_resolventTransform_zero_in_gap (compactCauchyMeasure_ne_zero hmuN)
    (compactCauchyMeasure_null_gap mu hgap) hx hy
    ((originalKelvinGreen_critical_iff_cauchy_zero enum D labels ha hb hE hmin hU hk hk1 hden hmu (hpΩ hx)).mp hxcrit)
    ((originalKelvinGreen_critical_iff_cauchy_zero enum D labels ha hb hE hmin hU hk hk1 hden hmu (hpΩ hy)).mp hycrit)

theorem originalKelvinGreen_gradient_deriv_ne_zero_in_gap {a b x : ℝ}
    (hgap : Disjoint (compactSpectrum E) (Ioo a b)) (hx : x∈Ioo a b) :
    deriv (complexGreenDifferential (originalKelvinGreen D)) (x : ℂ)≠0 := by
  letI : IsProbabilityMeasure mu := hmu.1
  haveI : IsFiniteMeasure (compactCauchyMeasure mu) := by dsimp only [compactCauchyMeasure];infer_instance
  have hmuN : mu≠0 := Measure.measure_univ_pos.mp (by simp)
  have hxΩ : (x : ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    exact Set.disjoint_left.mp hgap (by simpa only [ofReal_re] using h.2) hx
  have hΩ : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  have heq : complexGreenDifferential (originalKelvinGreen D)=ᶠ[𝓝 (x : ℂ)]
      resolventTransform (compactCauchyMeasure mu) := by
    filter_upwards [hΩ.mem_nhds hxΩ] with z hz
    exact complexGreenDifferential_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden hmu hz
  rw [heq.deriv_eq]
  exact deriv_resolventTransform_ne_zero_in_gap (compactCauchyMeasure_ne_zero hmuN)
    (compactCauchyMeasure_null_gap mu hgap) hx

#print axioms fderiv_zero_iff_complexGreenDifferential_zero
#print axioms complexGreenDifferential_originalKelvinGreen
#print axioms originalKelvinGreen_critical_iff_cauchy_zero
#print axioms originalKelvinGreen_critical_is_real
#print axioms originalKelvinGreen_critical_unique_in_gap
#print axioms originalKelvinGreen_gradient_deriv_ne_zero_in_gap

end Cantor.InverseSpectral.InfiniteAbel
