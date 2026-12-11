module

public import Cantor.ThinSpectrum.EllipticFloquet

/-!
# The explicit Floquet conjugacy acts on actual ODE monodromy

Canonical Hill's Cauchy-data representation identifies the positive solution
frame with the actual real fundamental matrix. Inverting the frame identifies
the genuine two-endpoint transfer and the monodromy at every base point.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Matrix

theorem hill_cauchyFrame_action {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w) (x : ℝ) :
    (hillSolutionPair hw).cauchyFrame x=
      realFundamental V E x*(hillSolutionPair hw).cauchyFrame 0 := by
  have hR := congrArg Complex.re (hw.eq_add hV.neg x)
  have hI := congrArg Complex.im (hw.eq_add hV.neg x)
  have hdR := congrArg Complex.re (hw.deriv_eq_add hV.neg x)
  have hdI := congrArg Complex.im (hw.deriv_eq_add hV.neg x)
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg,
    TauCeti.deriv_hillWI_ofReal_im hV.neg,TauCeti.deriv_hillWII_ofReal_im hV.neg,
    mul_zero,sub_zero,zero_add] at hR hI hdR hdI
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [RealSchrodingerPair.cauchyFrame,hillSolutionPair,realFundamental,
      Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hR
  · simpa [RealSchrodingerPair.cauchyFrame,hillSolutionPair,realFundamental,
      Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hI
  · simpa [RealSchrodingerPair.cauchyFrame,hillSolutionPair,realFundamental,
      Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hdR
  · simpa [RealSchrodingerPair.cauchyFrame,hillSolutionPair,realFundamental,
      Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hdI

theorem realFundamental_eq_floquet_conjugacy {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) (x : ℝ) :
    realFundamental V E x=
      ((hillSolutionPair hw).conjugacy x)⁻¹*(hillSolutionPair hw).conjugacy 0 := by
  let p := hillSolutionPair hw
  have hdet : IsUnit (p.cauchyFrame 0).det := by
    rw [p.det_cauchyFrame]
    exact isUnit_iff_ne_zero.mpr hW.ne'
  calc
    realFundamental V E x=p.transfer x 0 := by
      dsimp [RealSchrodingerPair.transfer]
      rw [hill_cauchyFrame_action hV hw x,Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet,mul_one]
    _ = _ := p.transfer_eq_conjugacy hW x 0

/-- Actual ODE transfer between two arbitrary points. -/
def realTransfer (V : ℝ → ℝ) (E t s : ℝ) : Matrix2 :=
  realFundamental V E t*(realFundamental V E s)⁻¹

theorem realTransfer_eq_floquet_conjugacy {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) (t s : ℝ) :
    realTransfer V E t s=
      ((hillSolutionPair hw).conjugacy t)⁻¹*(hillSolutionPair hw).conjugacy s := by
  let p := hillSolutionPair hw
  have hdet0 : IsUnit (p.conjugacy 0).det := by rw [p.det_conjugacy hW]; exact isUnit_one
  have hdets : IsUnit (p.conjugacy s).det := by rw [p.det_conjugacy hW]; exact isUnit_one
  rw [realTransfer,realFundamental_eq_floquet_conjugacy hV hw hW t,
    realFundamental_eq_floquet_conjugacy hV hw hW s,Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hdets]
  change (p.conjugacy t)⁻¹*p.conjugacy 0*((p.conjugacy 0)⁻¹*p.conjugacy s)=_
  calc
    _ = (p.conjugacy t)⁻¹*(p.conjugacy 0*(p.conjugacy 0)⁻¹)*p.conjugacy s := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hdet0,mul_one]

theorem rotation_inv {a b : ℝ} (hab : a^2+b^2=1) : (rotation a b)⁻¹=rotation a (-b) := by
  have hdet : (rotation a b).det=1 := by simpa [rotation,Matrix.det_fin_two,pow_two] using hab
  rw [Matrix.inv_def,hdet,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- At every base point the actual period-monodromy is conjugate to a
rotation by the explicit normalized positive-Wronskian solution frame. -/
theorem hill_actual_period_monodromy_eq_conjugacy {V : ℝ → ℝ} {E T : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) (s : ℝ) :
    realTransfer V E (s+T) s=
      ((hillSolutionPair hw).conjugacy s)⁻¹*rotation rho.re (-rho.im)*
        (hillSolutionPair hw).conjugacy s := by
  have hphase : (hillSolutionPair hw).conjugacy (s+T)=
      rotation rho.re rho.im*(hillSolutionPair hw).conjugacy s := by
    apply RealSchrodingerPair.conjugacy_floquet_rotation
    · simpa [hillSolutionPair,Complex.mul_re] using congrArg Complex.re (hfloquet s)
    · simpa [hillSolutionPair,Complex.mul_im,add_comm] using congrArg Complex.im (hfloquet s)
    · simpa [hillSolutionPair,Complex.mul_re] using
        congrArg Complex.re (hill_deriv_floquet hw hfloquet s)
    · simpa [hillSolutionPair,Complex.mul_im,add_comm] using
        congrArg Complex.im (hill_deriv_floquet hw hfloquet s)
  rw [realTransfer_eq_floquet_conjugacy hV hw hW,hphase,Matrix.mul_inv_rev,rotation_inv hrho]

#print axioms hill_cauchyFrame_action
#print axioms realTransfer_eq_floquet_conjugacy
#print axioms hill_actual_period_monodromy_eq_conjugacy

end Cantor.ThinSpectrum

