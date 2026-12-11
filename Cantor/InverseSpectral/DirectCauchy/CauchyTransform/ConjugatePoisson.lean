module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.SignedExponential
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Fourier

/-! # The literal conjugate Poisson kernel and its quadratic Fourier transform

The signed exponential computation is combined with the canonical Tau Ceti
`Integrable.coeFn_fourierInv_toLp` Plancherel compatibility theorem. Thus the
non-integrable conjugate kernel is identified using its genuine `L²` class,
without applying the `L¹` Fourier integral to that kernel.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti
open scoped FourierTransform Real ENNReal

def conjugatePoissonKernel (y x : ℝ) : ℂ :=
  ((x/(Real.pi*(x^2+y^2)) : ℝ) : ℂ)

def conjugatePoissonSymbol (y : ℝ) : ℝ → ℂ :=
  (-I) • signedExponential (2*Real.pi*y)

theorem memLp_signedExponential {a : ℝ} (ha : 0<a) (p : ℝ≥0∞) :
    MemLp (signedExponential a) p volume := by
  have hbase : MemLp (fun x : ℝ => (Real.exp (-(a*|x|)):ℂ)) p volume :=
    (memLp_exp_neg_mul_abs ha p).ofReal
  refine hbase.of_le ?_ ?_
  · exact (measurable_realSign_complex.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    dsimp only [signedExponential]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_realSign_complex_le_one x)
      (norm_nonneg _)).trans_eq (one_mul _)

theorem integrable_signedExponential {a : ℝ} (ha : 0<a) :
    Integrable (signedExponential a) volume :=
  memLp_one_iff_integrable.mp (memLp_signedExponential ha 1)

theorem memLp_conjugatePoissonSymbol {y : ℝ} (hy : 0<y) (p : ℝ≥0∞) :
    MemLp (conjugatePoissonSymbol y) p volume :=
  (memLp_signedExponential (by positivity) p).const_smul (-I)

theorem integrable_conjugatePoissonSymbol {y : ℝ} (hy : 0<y) :
    Integrable (conjugatePoissonSymbol y) volume :=
  memLp_one_iff_integrable.mp (memLp_conjugatePoissonSymbol hy 1)

theorem fourierInv_conjugatePoissonSymbol {y : ℝ} (hy : 0<y) (x : ℝ) :
    𝓕⁻ (conjugatePoissonSymbol y) x=conjugatePoissonKernel y x := by
  rw [Real.fourierInv_eq_fourier_neg,conjugatePoissonSymbol,
    Real.fourier_const_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [fourier_signedExponential (by positivity)]
  unfold conjugatePoissonKernel
  have hden : x^2+y^2≠0 := by positivity
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden' : (x:ℂ)^2+(y:ℂ)^2≠0 := by exact_mod_cast hden
  have hfactor : (2*Real.pi*y)^2+(2*Real.pi*(-x))^2=
      4*Real.pi^2*(x^2+y^2) := by ring
  rw [hfactor]
  push_cast
  field_simp [hpi,hden']
  simp only [I_sq]
  ring

theorem memLp_conjugatePoissonKernel {y : ℝ} (hy : 0<y) :
    MemLp (conjugatePoissonKernel y) 2 volume := by
  have hs := memLp_conjugatePoissonSymbol hy 2
  have he := (integrable_conjugatePoissonSymbol hy).coeFn_fourierInv_toLp hs
  exact (Lp.memLp (𝓕⁻ (hs.toLp _))).ae_eq
    (he.trans (.of_forall (fourierInv_conjugatePoissonSymbol hy)))

theorem fourier_conjugatePoissonKernel {y : ℝ} (hy : 0<y) :
    ⇑(𝓕 ((memLp_conjugatePoissonKernel hy).toLp _) : Lp ℂ 2 volume)=ᵐ[volume]
      conjugatePoissonSymbol y := by
  have hs := memLp_conjugatePoissonSymbol hy 2
  have he := (integrable_conjugatePoissonSymbol hy).coeFn_fourierInv_toLp hs
  have hclass : (memLp_conjugatePoissonKernel hy).toLp _=𝓕⁻ (hs.toLp _) := by
    apply Lp.ext
    exact (memLp_conjugatePoissonKernel hy).coeFn_toLp.trans
      ((he.trans (.of_forall (fourierInv_conjugatePoissonSymbol hy))).symm)
  rw [hclass,FourierTransform.fourier_fourierInv_eq]
  exact hs.coeFn_toLp

#print axioms memLp_signedExponential
#print axioms integrable_signedExponential
#print axioms memLp_conjugatePoissonSymbol
#print axioms integrable_conjugatePoissonSymbol
#print axioms fourierInv_conjugatePoissonSymbol
#print axioms memLp_conjugatePoissonKernel
#print axioms fourier_conjugatePoissonKernel

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
