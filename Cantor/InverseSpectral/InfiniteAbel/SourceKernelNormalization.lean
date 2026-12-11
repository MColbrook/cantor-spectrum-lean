module

public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelConjugation

/-! # The literal source kernel is strictly positive at its actual base point

The actual normalized logarithms are real at physical -1. This follows
from their proved logarithmic reflection, whose normalization was fixed
from the actual Green values. The kernel is therefore the exponential
of a real number, giving strict positivity, not just a real value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceKernelLog_negative_one_real (theta : Divisors ℕ) :
    (d.sourceKernelLog hE hmin hU theta (-1)).im=0 := by
  have hm : (-1 : ℂ)∉realRay 0 := by intro h;have hr:=h.2;norm_num at hr
  have href : conj (d.referenceGreenLog hE hmin hU (-1))=d.referenceGreenLog hE hmin hU (-1) := by
    simpa only [map_neg,map_one] using (d.referenceGreenLog_conj hE hmin hU hm).symm
  have hnode : conj (d.nodeGreenLog hE hmin hU theta (-1))=d.nodeGreenLog hE hmin hU theta (-1) := by
    simpa only [map_neg,map_one] using (d.nodeGreenLog_conj hE hmin hU theta hm).symm
  have hlog : conj (d.sourceKernelLog hE hmin hU theta (-1))=d.sourceKernelLog hE hmin hU theta (-1) := by
    simp only [sourceKernelLog,d.greenRationalLog_negative_one hE hmin hU,zero_add,
      map_div₀,map_add,map_ofNat,href,hnode]
  have hi := congrArg Complex.im hlog
  simp only [conj_im] at hi
  linarith

theorem sourceKernelBranch_negative_one_eq_real_exp (theta : Divisors ℕ) :
    d.sourceKernelBranch hE hmin hU theta (-1)=
      (Real.exp (d.sourceKernelLog hE hmin hU theta (-1)).re : ℂ) := by
  have hreal : d.sourceKernelLog hE hmin hU theta (-1)=
      ((d.sourceKernelLog hE hmin hU theta (-1)).re : ℂ) := by
    apply Complex.ext
    · simp only [ofReal_re]
    · simpa only [ofReal_im] using d.sourceKernelLog_negative_one_real hE hmin hU theta
  rw [sourceKernelBranch,hreal,←Complex.ofReal_exp]
  simp only [ofReal_re]

theorem sourceKernelBranch_negative_one_pos (theta : Divisors ℕ) :
    0<(d.sourceKernelBranch hE hmin hU theta (-1)).re ∧
      (d.sourceKernelBranch hE hmin hU theta (-1)).im=0 := by
  rw [d.sourceKernelBranch_negative_one_eq_real_exp hE hmin hU theta]
  exact ⟨Real.exp_pos _,rfl⟩

#print axioms sourceKernelLog_negative_one_real
#print axioms sourceKernelBranch_negative_one_eq_real_exp
#print axioms sourceKernelBranch_negative_one_pos

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
