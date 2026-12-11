module

public import Cantor.ThinSpectrum.FloquetEnergy
public import Cantor.ThinSpectrum.MatrixGrowth
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

/-!
# Explicit normalized Floquet conjugacy and its integral norm bound

The matrix is built from the real and imaginary parts of a genuine classical
Schrödinger solution. Its Wronskian is proved constant by differentiation,
and normalization by its positive square root gives determinant one. The
Hilbert–Schmidt norm identity and its period-integral estimate follow exactly.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.RealSchrodingerPair

open Set MeasureTheory Matrix

variable {V : ℝ → ℝ} {E : ℝ} (p : RealSchrodingerPair V E)

def wronskian (x : ℝ) : ℝ := p.u x*p.dv x-p.du x*p.v x

theorem hasDerivAt_wronskian (x : ℝ) : HasDerivAt p.wronskian 0 x := by
  have hd := ((p.deriv_u x).mul (p.deriv_dv x)).sub
    ((p.deriv_du x).mul (p.deriv_v x))
  change HasDerivAt (p.u*p.dv-p.du*p.v) 0 x
  convert hd using 1
  ring

theorem wronskian_eq (x : ℝ) : p.wronskian x=p.wronskian 0 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := x) (fun y _ => p.hasDerivAt_wronskian y)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 x)
  simpa only [intervalIntegral.integral_zero,sub_eq_zero] using hFTC.symm

/-- The inverse normalized real/imaginary solution frame. -/
def conjugacy (x : ℝ) : Matrix2 :=
  !![p.dv x/Real.sqrt (p.wronskian 0), -p.v x/Real.sqrt (p.wronskian 0);
     -p.du x/Real.sqrt (p.wronskian 0), p.u x/Real.sqrt (p.wronskian 0)]

/-- The actual Cauchy-data frame of the two real solutions. -/
def cauchyFrame (x : ℝ) : Matrix2 := !![p.u x,p.v x;p.du x,p.dv x]

theorem det_cauchyFrame (x : ℝ) : (p.cauchyFrame x).det=p.wronskian 0 := by
  simpa [cauchyFrame,Matrix.det_fin_two,wronskian,mul_comm] using p.wronskian_eq x

/-- The Cauchy-data transfer determined by this fundamental solution pair. -/
def transfer (t s : ℝ) : Matrix2 := p.cauchyFrame t*(p.cauchyFrame s)⁻¹

theorem conjugacy_eq_smul_inv_frame (hW : 0 < p.wronskian 0) (x : ℝ) :
    p.conjugacy x=Real.sqrt (p.wronskian 0) • (p.cauchyFrame x)⁻¹ := by
  have hsqrt : (Real.sqrt (p.wronskian 0))^2=p.wronskian 0 := Real.sq_sqrt hW.le
  have hsqrtne : Real.sqrt (p.wronskian 0)≠0 := (Real.sqrt_pos.mpr hW).ne'
  have hscale : Real.sqrt (p.wronskian 0)*(p.wronskian 0)⁻¹=
      (Real.sqrt (p.wronskian 0))⁻¹ := by
    field_simp [hW.ne',hsqrtne]
    nlinarith
  rw [Matrix.inv_def,p.det_cauchyFrame x,Ring.inverse_eq_inv,smul_smul,hscale]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugacy,cauchyFrame,Matrix.adjugate_fin_two,div_eq_mul_inv,mul_comm]

theorem det_conjugacy (hW : 0 < p.wronskian 0) (x : ℝ) : (p.conjugacy x).det=1 := by
  have hsqrt : (Real.sqrt (p.wronskian 0))^2=p.wronskian 0 := Real.sq_sqrt hW.le
  have hsqrtne : Real.sqrt (p.wronskian 0)≠0 := (Real.sqrt_pos.mpr hW).ne'
  have hw := p.wronskian_eq x
  change p.u x*p.dv x-p.du x*p.v x=p.wronskian 0 at hw
  simp [conjugacy,Matrix.det_fin_two]
  field_simp [hsqrtne]
  nlinarith

theorem inv_conjugacy_eq_smul_frame (hW : 0 < p.wronskian 0) (x : ℝ) :
    (p.conjugacy x)⁻¹=(Real.sqrt (p.wronskian 0))⁻¹ • p.cauchyFrame x := by
  rw [Matrix.inv_def,p.det_conjugacy hW x,Ring.inverse_one,one_smul,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugacy,cauchyFrame,div_eq_mul_inv,mul_comm]

/-- Actual Cauchy-data transfer, with both endpoints, is the quotient of the
two normalized conjugacies. -/
theorem transfer_eq_conjugacy (hW : 0 < p.wronskian 0) (t s : ℝ) :
    p.transfer t s=(p.conjugacy t)⁻¹*p.conjugacy s := by
  have hsqrtne : Real.sqrt (p.wronskian 0)≠0 := (Real.sqrt_pos.mpr hW).ne'
  rw [p.inv_conjugacy_eq_smul_frame hW t,p.conjugacy_eq_smul_inv_frame hW s]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hsqrtne,one_smul]
  rfl

theorem conjugacy_floquet_rotation {s t a b : ℝ}
    (hu : p.u t=a*p.u s-b*p.v s) (hv : p.v t=b*p.u s+a*p.v s)
    (hdu : p.du t=a*p.du s-b*p.dv s) (hdv : p.dv t=b*p.du s+a*p.dv s) :
    p.conjugacy t=rotation a b*p.conjugacy s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugacy,rotation,Matrix.mul_apply,Fin.sum_univ_two,hu,hv,hdu,hdv] <;> ring

theorem hsSq_conjugacy (hW : 0 < p.wronskian 0) (x : ℝ) :
    hsSq (p.conjugacy x)=(p.mass x+p.energy x)/p.wronskian 0 := by
  simp [conjugacy,hsSq,mass,energy,div_pow,Real.sq_sqrt hW.le]
  ring

theorem hsNorm_conjugacy_sq (hW : 0 < p.wronskian 0) (x : ℝ) :
    (hsNorm (p.conjugacy x))^2=(p.mass x+p.energy x)/p.wronskian 0 := by
  rw [hsNorm,Real.sq_sqrt (hsSq_nonneg _),p.hsSq_conjugacy hW]

theorem integral_hsNorm_conjugacy_sq (hW : 0 < p.wronskian 0) (T : ℝ) :
    (∫ x in 0..T, (hsNorm (p.conjugacy x))^2) =
      (∫ x in 0..T, p.mass x+p.energy x)/p.wronskian 0 := by
  calc
    (∫ x in 0..T, (hsNorm (p.conjugacy x))^2) =
        ∫ x in 0..T, (p.mass x+p.energy x)/p.wronskian 0 := by
      apply intervalIntegral.integral_congr
      exact fun x _ => p.hsNorm_conjugacy_sq hW x
    _ = _ := intervalIntegral.integral_div _ _

/-- The solution-mass integral controls the actual normalized conjugacy norm
with an explicit constant throughout a bounded energy/potential window. -/
theorem integral_hsNorm_conjugacy_sq_le (hV : Continuous V) (hW : 0 < p.wronskian 0)
    {T a b R Q : ℝ} (hT : 0 ≤ T) (hE : |E| ≤ R)
    (hVbound : ∀ x ∈ Icc 0 T, |V x| ≤ Q) (hab : a^2+b^2=1)
    (hu : p.u T=a*p.u 0-b*p.v 0) (hv : p.v T=b*p.u 0+a*p.v 0)
    (hdu : p.du T=a*p.du 0-b*p.dv 0) (hdv : p.dv T=b*p.du 0+a*p.dv 0) :
    (∫ x in 0..T, (hsNorm (p.conjugacy x))^2) ≤
      (1+R+Q)*(∫ x in 0..T, p.mass x)/p.wronskian 0 := by
  rw [p.integral_hsNorm_conjugacy_sq hW T]
  exact div_le_div_of_nonneg_right
    (p.floquet_integral_total_energy_le hV hT hE hVbound hab hu hv hdu hdv) hW.le

#print axioms wronskian_eq
#print axioms det_conjugacy
#print axioms transfer_eq_conjugacy
#print axioms conjugacy_floquet_rotation
#print axioms hsSq_conjugacy
#print axioms integral_hsNorm_conjugacy_sq
#print axioms integral_hsNorm_conjugacy_sq_le

end Cantor.ThinSpectrum.RealSchrodingerPair
