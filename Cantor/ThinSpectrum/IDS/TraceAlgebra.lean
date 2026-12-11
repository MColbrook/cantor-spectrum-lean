module

public import Cantor.ThinSpectrum.IDS.Flow
public import Mathlib.Tactic.Linarith

/-! # Exact two-dimensional trace variation algebra

This elementary identity works with a fixed Cauchy-data frame. In particular
it does not assume or differentiate an energy-dependent Floquet eigenvector.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

def operatorTrace (D : PhaseSpace →L[ℝ] PhaseSpace) : ℝ :=
  (D (1,0)).1+(D (0,1)).2

theorem linearMap_apply_coordinates (D : PhaseSpace →L[ℝ] PhaseSpace) (v : PhaseSpace) :
    D v=(v.1*(D (1,0)).1+v.2*(D (0,1)).1,
      v.1*(D (1,0)).2+v.2*(D (0,1)).2) := by
  have hv : v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1) := by ext <;> simp
  calc
    D v=D (v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1)) := congrArg D hv
    _ = _ := by
      rw [map_add,map_smul,map_smul]
      rfl

theorem linear_wronskian_trace (D : PhaseSpace →L[ℝ] PhaseSpace) (p q : PhaseSpace) :
    wronskianForm p (D q)-wronskianForm q (D p)=
      wronskianForm p q*operatorTrace D := by
  rw [linearMap_apply_coordinates D q,linearMap_apply_coordinates D p]
  simp only [wronskianForm_apply,operatorTrace]
  ring

theorem rotation_trace_variation (D : PhaseSpace →L[ℝ] PhaseSpace) (p q : PhaseSpace)
    (a b : ℝ) (hab : a^2+b^2=1)
    (hcross : wronskianForm (a • p-b • q) (D q)=
      wronskianForm (b • p+a • q) (D p)) :
    wronskianForm p q*operatorTrace D=
      b*(wronskianForm (a • p-b • q) (D p)+
        wronskianForm (b • p+a • q) (D q)) := by
  let S := wronskianForm p (D p)+wronskianForm q (D q)
  let H := wronskianForm p (D q)-wronskianForm q (D p)
  have hsum : wronskianForm (a • p-b • q) (D p)+
      wronskianForm (b • p+a • q) (D q)=a*S+b*H := by
    simp [S,H,wronskianForm_apply,smul_eq_mul]
    ring
  have hcross' : a*H-b*S=0 := by
    calc
      a*H-b*S=wronskianForm (a • p-b • q) (D q)-
        wronskianForm (b • p+a • q) (D p) := by
          simp [S,H,wronskianForm_apply,smul_eq_mul]
          ring
      _ = 0 := sub_eq_zero.mpr hcross
  rw [hsum]
  have htrace : H=wronskianForm p q*operatorTrace D := linear_wronskian_trace D p q
  rw [← htrace]
  have hc := congrArg (fun z : ℝ => a*z) hcross'
  have hunit := congrArg (fun z : ℝ => z*H) hab
  nlinarith

#print axioms linear_wronskian_trace
#print axioms rotation_trace_variation

end Cantor.ThinSpectrum.IDS
