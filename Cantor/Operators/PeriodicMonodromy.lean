module

public import Cantor.Operators.PeriodicHill
public import Cantor.Operators.PeriodicMonodromyAlgebra
public import Cantor.ThinSpectrum.RealMonodromy

/-!
# Actual periodic band edges and actual monodromy

The monodromy entries are the actual canonical fundamental ODE solutions.
Their Cauchy-data representation and the exact determinant-one algebra
identify periodic spectral membership with trace +2. The multiplier lemma
also treats antiperiodic multipliers −1 without a Floquet oracle.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open TauCeti

theorem ofReal_re_eq_of_im_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

/-- The actual real fundamental matrix acts on arbitrary complex Cauchy data.
The identity follows from the genuine fundamental-solution expansion. -/
theorem hillSolution_realFundamental_cauchy {V : ℝ → ℝ} (hV : Continuous V)
    (energy t : ℝ) {w : ℝ → ℂ} (hw : IsHillSolution (-V) (energy : ℂ) w) :
    ((Cantor.ThinSpectrum.realFundamental V energy t 0 0 : ℂ) * w 0 +
      (Cantor.ThinSpectrum.realFundamental V energy t 0 1 : ℂ) * deriv w 0 = w t) ∧
    ((Cantor.ThinSpectrum.realFundamental V energy t 1 0 : ℂ) * w 0 +
      (Cantor.ThinSpectrum.realFundamental V energy t 1 1 : ℂ) * deriv w 0 = deriv w t) := by
  have hI : ((hillWI (-V) (energy : ℂ) t).re : ℂ) = hillWI (-V) (energy : ℂ) t :=
    ofReal_re_eq_of_im_zero (hillWI_ofReal_im hV.neg energy t)
  have hII : ((hillWII (-V) (energy : ℂ) t).re : ℂ) = hillWII (-V) (energy : ℂ) t :=
    ofReal_re_eq_of_im_zero (hillWII_ofReal_im hV.neg energy t)
  have hdI : ((deriv (hillWI (-V) (energy : ℂ)) t).re : ℂ) =
      deriv (hillWI (-V) (energy : ℂ)) t :=
    ofReal_re_eq_of_im_zero (deriv_hillWI_ofReal_im hV.neg energy t)
  have hdII : ((deriv (hillWII (-V) (energy : ℂ)) t).re : ℂ) =
      deriv (hillWII (-V) (energy : ℂ)) t :=
    ofReal_re_eq_of_im_zero (deriv_hillWII_ofReal_im hV.neg energy t)
  change (((hillWI (-V) (energy : ℂ) t).re : ℂ) * w 0 +
      ((hillWII (-V) (energy : ℂ) t).re : ℂ) * deriv w 0 = w t) ∧
    (((deriv (hillWI (-V) (energy : ℂ)) t).re : ℂ) * w 0 +
      ((deriv (hillWII (-V) (energy : ℂ)) t).re : ℂ) * deriv w 0 = deriv w t)
  rw [hI, hII, hdI, hdII]
  exact ⟨by simpa only [mul_comm] using (hw.eq_add hV.neg t).symm,
    by simpa only [mul_comm] using (hw.deriv_eq_add hV.neg t).symm⟩

/-- The exact actual monodromy criterion for multipliers whose square is one.
The ODE solution is genuinely constructed from nonzero Cauchy data. -/
theorem trace_eq_edge_iff_hillMultiplier {V : ℝ → ℝ} (hV : Continuous V)
    {T : ℝ} (hper : Function.Periodic V T) (energy ρ : ℝ) (hρ : ρ ^ 2 = 1) :
    Cantor.ThinSpectrum.realFundamental V energy T 0 0 +
      Cantor.ThinSpectrum.realFundamental V energy T 1 1 = 2 * ρ ↔
      ∃ w : ℝ → ℂ, IsHillSolution (-V) (energy : ℂ) w ∧ w ≠ 0 ∧
        ∀ x, w (x + T) = (ρ : ℂ) * w x := by
  have hQper : Function.Periodic (-V) T := fun x => congrArg Neg.neg (hper x)
  rw [detOne_edgeTrace_iff_complex_eigenvector _
    (Cantor.ThinSpectrum.det_realFundamental hV energy T) ρ hρ]
  constructor
  · rintro ⟨z₀, z₁, hz, he₀, he₁⟩
    obtain ⟨w, hw, hw₀, hw₁⟩ := exists_isHillSolution hV.neg (energy : ℂ) 0 z₀ z₁
    refine ⟨w, hw, ?_, ?_⟩
    · intro hwzero
      have hz₀ : z₀ = 0 := by simpa [hwzero] using hw₀.symm
      have hz₁ : z₁ = 0 := by simpa [hwzero] using hw₁.symm
      rcases hz with hz | hz
      · exact hz hz₀
      · exact hz hz₁
    · have heval := hillSolution_realFundamental_cauchy hV energy T hw
      rw [hw₀, hw₁] at heval
      apply (hw.forall_add_eq_mul_iff hV.neg hQper (ρ : ℂ)).mpr
      rw [hw₀, hw₁]
      exact ⟨heval.1.symm.trans he₀, heval.2.symm.trans he₁⟩
  · rintro ⟨w, hw, hw0, hmult⟩
    have hboundary := (hw.forall_add_eq_mul_iff hV.neg hQper (ρ : ℂ)).mp hmult
    have heval := hillSolution_realFundamental_cauchy hV energy T hw
    refine ⟨w 0, deriv w 0, ?_, heval.1.trans hboundary.1, heval.2.trans hboundary.2⟩
    by_contra hn
    push_neg at hn
    exact hw0 ((hw.eq_zero_iff hV.neg).mpr hn)

/-- Actual periodic Schrödinger spectral membership is exactly trace +2 of
the actual continuum monodromy over one period. -/
theorem periodicSchrodingerSpectrum_iff_trace_two {T : ℝ} [Fact (0 < T)]
    (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    energy ∈ periodicSchrodingerSpectrum T V ↔
      Cantor.ThinSpectrum.realFundamental (fun x : ℝ => V x) energy T 0 0 +
        Cantor.ThinSpectrum.realFundamental (fun x : ℝ => V x) energy T 1 1 = 2 := by
  have hV : Continuous (fun x : ℝ => V x) :=
    V.continuous.comp (AddCircle.continuous_mk' T)
  have hper : Function.Periodic (fun x : ℝ => V x) T := fun x => by simp
  rw [periodicSchrodingerSpectrum_iff_hillSolution]
  have h := trace_eq_edge_iff_hillMultiplier hV hper energy 1 (by norm_num)
  have hQ : -(fun x : ℝ => V x) = (fun x : ℝ => -V x) := by funext x; rfl
  rw [hQ] at h
  simpa only [Function.Periodic, Pi.neg_apply, Complex.ofReal_one, one_mul, mul_one] using
    h.symm

end Cantor.Operators

#print axioms Cantor.Operators.hillSolution_realFundamental_cauchy
#print axioms Cantor.Operators.trace_eq_edge_iff_hillMultiplier
#print axioms Cantor.Operators.periodicSchrodingerSpectrum_iff_trace_two
