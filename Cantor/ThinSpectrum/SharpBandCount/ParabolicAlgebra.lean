module

public import Cantor.ThinSpectrum.IDS.TraceAlgebra
public import Mathlib.Tactic.FinCases

/-! # Exact parabolic Cauchy-data frames and trace variation

These are real two-dimensional algebraic identities for the actual monodromy
argument. No differentiable eigenvector branch or endpoint phase derivative
is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open IDS

def matrixAction (M : Matrix2) (p : PhaseSpace) : PhaseSpace :=
  (M 0 0*p.1+M 0 1*p.2,M 1 0*p.1+M 1 1*p.2)

theorem exists_parabolic_frame (M : Matrix2) (s : ℝ)
    (hs : s^2=1) (hdet : M.det=1) (htrace : M 0 0+M 1 1=2*s)
    (hnonscalar : M≠s • (1:Matrix2)) :
    ∃ p q : PhaseSpace, wronskianForm p q≠0 ∧
      matrixAction M p=s • p ∧ matrixAction M q=p+s • q := by
  have hd : M 1 1=2*s-M 0 0 := by linarith
  have hdet' := hdet
  rw [Matrix.det_fin_two,hd] at hdet'
  by_cases hb : M 0 1=0
  · have ha : M 0 0=s := by rw [hb] at hdet'; nlinarith [sq_nonneg (M 0 0-s)]
    have hd' : M 1 1=s := by linarith
    have hc : M 1 0≠0 := by
      intro hc
      apply hnonscalar
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,ha,hd',hb,hc]
    refine ⟨(0,M 1 0),(1,0),?_,?_,?_⟩
    · simpa [wronskianForm_apply] using neg_ne_zero.mpr hc
    · ext <;> simp [matrixAction,ha,hd',hb,smul_eq_mul]
    · ext <;> simp [matrixAction,ha,hd',hb,smul_eq_mul]
  · refine ⟨(M 0 1,s-M 0 0),(0,1),?_,?_,?_⟩
    · simpa [wronskianForm_apply] using hb
    · ext
      · simp only [matrixAction,Prod.fst,Prod.smul_fst,smul_eq_mul]
        ring
      · simp only [matrixAction,Prod.snd,Prod.smul_snd,smul_eq_mul]
        rw [hd]
        nlinarith [hs]
    · ext
      · simp [matrixAction,smul_eq_mul]
      · simp [matrixAction,smul_eq_mul]
        linarith

theorem parabolic_trace_variation (D : PhaseSpace→L[ℝ]PhaseSpace)
    (p q : PhaseSpace) (s : ℝ) (hs : s^2=1)
    (hcross : wronskianForm (s • p) (D q)=wronskianForm (p+s • q) (D p)) :
    wronskianForm p q*operatorTrace D=wronskianForm (s • p) (D p) := by
  let H := wronskianForm p (D q)-wronskianForm q (D p)
  let K := wronskianForm p (D p)
  have hcross' : s*H-K=0 := by
    calc
      s*H-K=wronskianForm (s • p) (D q)-wronskianForm (p+s • q) (D p) := by
        simp [H,K,wronskianForm_apply,smul_eq_mul]
        ring
      _=0 := sub_eq_zero.mpr hcross
  have hc := congrArg (fun z : ℝ=>s*z) hcross'
  have hunit := congrArg (fun z : ℝ=>z*H) hs
  have htrace : H=wronskianForm p q*operatorTrace D := linear_wronskian_trace D p q
  have hrhs : wronskianForm (s • p) (D p)=s*K := by
    simp [K,wronskianForm_apply,smul_eq_mul]
  rw [hrhs,←htrace]
  nlinarith

#print axioms exists_parabolic_frame
#print axioms parabolic_trace_variation

end Cantor.ThinSpectrum.SharpBandCount
