module

public import Cantor.ThinSpectrum.RealMonodromy
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Actual stable/unstable Floquet solutions at hyperbolic energies

Eigenvector existence is reused from Mathlib through the genuine matrix-to-
linear-map algebra equivalence. The canonical Hill Cauchy-data solutions then
realize those vectors as actual nonzero Floquet solutions. Distinct reciprocal
multipliers imply nonzero actual Wronskian by the canonical uniqueness proof.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Matrix

theorem exists_real_matrix_eigenvector {A : Matrix2} {r : ℝ} (hr : r ∈ spectrum ℝ A) :
    ∃ v : Fin 2 → ℝ, v≠0 ∧ A *ᵥ v=r • v := by
  have hr' : r ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) := by rwa [AlgEquiv.spectrum_eq]
  obtain ⟨v,hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hr').exists_hasEigenvector
  exact ⟨v,hv.2,by simpa only [Matrix.toLinAlgEquiv'_apply] using hv.apply_eq_smul⟩

theorem exists_real_floquet_solution_of_spectral_value {V : ℝ → ℝ} (hV : Continuous V)
    {E T r : ℝ} (hper : Function.Periodic V T) (hr : r ∈ spectrum ℝ (realFundamental V E T)) :
    ∃ w : ℝ → ℂ, TauCeti.IsHillSolution (-V) (E:ℂ) w ∧ w≠0 ∧
      (∀ x, w (x+T)=(r:ℂ)*w x) ∧ ∀ x, (w x).im=0 := by
  obtain ⟨v,hvne,hvec⟩ := exists_real_matrix_eigenvector hr
  have hvec0 := congrFun hvec 0
  have hvec1 := congrFun hvec 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] at hvec0 hvec1
  let w : ℝ → ℂ := (v 0:ℂ) • TauCeti.hillWI (-V) (E:ℂ)+(v 1:ℂ) • TauCeti.hillWII (-V) (E:ℂ)
  have hw : TauCeti.IsHillSolution (-V) (E:ℂ) w :=
    ((TauCeti.isHillSolution_hillWI (-V) (E:ℂ)).smul (v 0:ℂ)).add
      ((TauCeti.isHillSolution_hillWII (-V) (E:ℂ)).smul (v 1:ℂ))
  have h0 : w 0=(v 0:ℂ) := by simp [w,TauCeti.hillWI_zero hV.neg]
  have hd0 : deriv w 0=(v 1:ℂ) :=
    TauCeti.deriv_smul_hillWI_add_smul_hillWII_zero hV.neg (v 0:ℂ) (v 1:ℂ)
  have hWT : w T=(r:ℂ)*w 0 := by
    rw [hw.eq_add hV.neg T]
    simp only [h0,hd0]
    apply Complex.ext
    · simpa [realFundamental,Complex.mul_re,mul_comm] using! hvec0
    · simp [Complex.mul_im,TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg]
  have hdWT : deriv w T=(r:ℂ)*deriv w 0 := by
    rw [hw.deriv_eq_add hV.neg T]
    simp only [h0,hd0]
    apply Complex.ext
    · simpa [realFundamental,Complex.mul_re,mul_comm] using! hvec1
    · simp [Complex.mul_im,TauCeti.deriv_hillWI_ofReal_im hV.neg,TauCeti.deriv_hillWII_ofReal_im hV.neg]
  have hQper : Function.Periodic (-V) T := by intro x; simpa using congrArg Neg.neg (hper x)
  refine ⟨w,hw,?_,(hw.forall_add_eq_mul_iff hV.neg hQper (r:ℂ)).mpr ⟨hWT,hdWT⟩,?_⟩
  · intro hz
    have hz0 : (v 0:ℂ)=0 := by rw [← h0,hz]; rfl
    have hz1 : (v 1:ℂ)=0 := by rw [← hd0,hz]; simp
    apply hvne
    ext i
    fin_cases i
    · exact Complex.ofReal_eq_zero.mp hz0
    · exact Complex.ofReal_eq_zero.mp hz1
  · intro x
    simp [w,Complex.mul_im,TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg]

theorem exists_hyperbolic_floquet_pair {V : ℝ → ℝ} (hV : Continuous V) {E T : ℝ}
    (hper : Function.Periodic V T)
    (hhyper : 2 < |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1|) :
    ∃ r : ℝ, 1 < |r| ∧ ∃ u v : ℝ → ℂ,
      TauCeti.IsHillSolution (-V) (E:ℂ) u ∧ TauCeti.IsHillSolution (-V) (E:ℂ) v ∧
      u≠0 ∧ v≠0 ∧ (∀ x, u (x+T)=(r:ℂ)*u x) ∧
      (∀ x, v (x+T)=((r⁻¹:ℝ):ℂ)*v x) ∧
      u 0*deriv v 0-deriv u 0*v 0≠0 := by
  let A := realFundamental V E T
  have hdet : A.det=1 := det_realFundamental hV E T
  obtain ⟨r,hr,hrlarge⟩ := exists_expanding_real_spectral_value hdet hhyper
  have hrne : r≠0 := by intro h; rw [h,abs_zero] at hrlarge; linarith
  have hquad := (matrix2_mem_real_spectrum_iff A r).mp hr
  rw [hdet] at hquad
  have hrinv : r⁻¹ ∈ spectrum ℝ A := by
    apply (matrix2_mem_real_spectrum_iff A (r⁻¹)).mpr
    rw [hdet]
    field_simp [hrne]
    nlinarith [hquad]
  have hrneq : r≠r⁻¹ := by
    intro heq
    have hm := congrArg (fun z : ℝ => r*z) heq
    rw [mul_inv_cancel₀ hrne] at hm
    nlinarith [sq_abs r,abs_nonneg r]
  obtain ⟨u,hu,hu0,hmu,_⟩ := exists_real_floquet_solution_of_spectral_value hV hper hr
  obtain ⟨v,hv,hv0,hmv,_⟩ := exists_real_floquet_solution_of_spectral_value hV hper hrinv
  refine ⟨r,hrlarge,u,v,hu,hv,hu0,hv0,hmu,hmv,?_⟩
  exact hu.wronskian_ne_zero_of_ne hV.neg hv hu0 hv0 (Complex.ofReal_injective.ne hrneq) hmu hmv

#print axioms exists_real_matrix_eigenvector
#print axioms exists_real_floquet_solution_of_spectral_value
#print axioms exists_hyperbolic_floquet_pair

end Cantor.ThinSpectrum
