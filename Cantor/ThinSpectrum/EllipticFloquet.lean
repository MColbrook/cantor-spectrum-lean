module

public import Cantor.ThinSpectrum.RealMonodromy
public import Cantor.ThinSpectrum.EllipticData

/-!
# An actual positive-Wronskian Floquet solution at every elliptic energy

The solution is the canonical Hill combination w_I+(x+iy)w_II. The positive
imaginary eigenvector is explicitly constructed from the actual monodromy,
and the full Floquet relation follows from canonical ODE uniqueness. Neither
existence of the solution nor positivity of its Wronskian is postulated.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

theorem exists_positive_floquet_solution {V : ℝ → ℝ} (hV : Continuous V) {T E : ℝ}
    (hper : Function.Periodic V T)
    (helliptic : |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1| < 2) :
    ∃ w : ℝ → ℂ, TauCeti.IsHillSolution (-V) (E:ℂ) w ∧ w≠0 ∧
      ∃ rho : ℂ, rho.re^2+rho.im^2=1 ∧ (∀ t, w (t+T)=rho*w t) ∧
        0 < (w 0).re*(deriv w 0).im-(deriv w 0).re*(w 0).im := by
  obtain ⟨x,y,a,b,hy,hab,hfirst,hfirsti,hsecond,hsecondi⟩ :=
    exists_elliptic_floquet_data (det_realFundamental hV E T) helliptic
  let z : ℂ := ⟨x,y⟩
  let rho : ℂ := ⟨a,b⟩
  let w : ℝ → ℂ := (1:ℂ) • TauCeti.hillWI (-V) (E:ℂ)+z • TauCeti.hillWII (-V) (E:ℂ)
  have hw : TauCeti.IsHillSolution (-V) (E:ℂ) w :=
    ((TauCeti.isHillSolution_hillWI (-V) (E:ℂ)).smul 1).add
      ((TauCeti.isHillSolution_hillWII (-V) (E:ℂ)).smul z)
  have h0 : w 0=1 := by simp [w,TauCeti.hillWI_zero hV.neg]
  have hd0 : deriv w 0=z := TauCeti.deriv_smul_hillWI_add_smul_hillWII_zero hV.neg 1 z
  have hWT : w T=rho := by
    rw [hw.eq_add hV.neg T,h0,hd0,one_mul]
    apply Complex.ext
    · simpa [realFundamental,z,rho,Complex.mul_re,
        TauCeti.hillWII_ofReal_im hV.neg,mul_comm] using! hfirst
    · simpa [realFundamental,z,rho,Complex.mul_im,
        TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg,mul_comm] using! hfirsti
  have hdWT : deriv w T=rho*z := by
    rw [hw.deriv_eq_add hV.neg T,h0,hd0,one_mul]
    apply Complex.ext
    · simpa [realFundamental,z,rho,Complex.mul_re,
        TauCeti.deriv_hillWII_ofReal_im hV.neg,mul_comm] using! hsecond
    · simpa [realFundamental,z,rho,Complex.mul_im,
        TauCeti.deriv_hillWI_ofReal_im hV.neg,TauCeti.deriv_hillWII_ofReal_im hV.neg,mul_comm,add_comm]
        using! hsecondi
  have hQper : Function.Periodic (-V) T := by
    intro t
    simpa using congrArg Neg.neg (hper t)
  have hfloquet : ∀ t, w (t+T)=rho*w t :=
    (hw.forall_add_eq_mul_iff hV.neg hQper rho).mpr
      ⟨by rw [h0,mul_one]; exact hWT,by rw [hd0]; exact hdWT⟩
  refine ⟨w,hw,?_,rho,?_,hfloquet,?_⟩
  · intro hz
    have hz0 := congrFun hz 0
    rw [h0] at hz0
    simp at hz0
  · exact hab
  · rw [h0,hd0]
    simpa [z] using hy

#print axioms exists_positive_floquet_solution

end Cantor.ThinSpectrum
