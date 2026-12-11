module

public import Cantor.InverseSpectral.Realization.InterlacingArgument
public import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
public import TauCeti.Analysis.Calculus.Deriv.InjOn
public import Mathlib.Analysis.Complex.Convex

/-! # Constructed univalent finite-gap quasimomentum primitive

The actual critical roots determine the normalized hyperelliptic
differential. Disjoint-gap argument variation proves its strictly positive
real part. The actual wedge integral is therefore globally injective on the
upper half-plane. Its present normalization is at i; identifying the exact
comb image and spectral boundary normalization remains separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set UpperHalfPlane
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def criticalDifferentialLog (z : ℂ) : ℂ :=
  -Complex.log z/2+∑j : Fin N, (Complex.log (z-(D.criticalRoot j : ℂ))-
    (Complex.log (z-(D.left j : ℂ))+Complex.log (z-(D.right j : ℂ)))/2)

theorem criticalDifferentialLog_im (z : ℂ) :
    (D.criticalDifferentialLog z).im= -z.arg/2+∑j : Fin N,
      ((z-(D.criticalRoot j : ℂ)).arg-
        ((z-(D.left j : ℂ)).arg+(z-(D.right j : ℂ)).arg)/2) := by
  simp [criticalDifferentialLog,Complex.log_im]

theorem criticalDifferentialLog_im_mem {z : ℂ} (hz : 0<z.im) :
    (D.criticalDifferentialLog z).im∈Ioo (-Real.pi/2) (Real.pi/2) := by
  have hlo : (∑j : Fin N, (z-(D.left j : ℂ)).arg)≤
      ∑j : Fin N, (z-(D.criticalRoot j : ℂ)).arg :=
    Finset.sum_le_sum (fun j _ => (strictMono_arg_sub_real hz).monotone (D.criticalRoot_mem j).1.le)
  have hhi : (∑j : Fin N, (z-(D.criticalRoot j : ℂ)).arg)≤
      ∑j : Fin N, (z-(D.right j : ℂ)).arg :=
    Finset.sum_le_sum (fun j _ => (strictMono_arg_sub_real hz).monotone (D.criticalRoot_mem j).2.le)
  have hgap := D.sum_gap_arguments_lt hz
  simp only [Finset.sum_sub_distrib] at hgap
  have harg : 0<z.arg := by simpa using (arg_sub_real_mem_Ioo hz 0).1
  have hadd : (∑j : Fin N, ((z-(D.left j : ℂ)).arg+(z-(D.right j : ℂ)).arg))=
      (∑j : Fin N, (z-(D.left j : ℂ)).arg)+(∑j : Fin N, (z-(D.right j : ℂ)).arg) :=
    Finset.sum_add_distrib
  rw [D.criticalDifferentialLog_im]
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  constructor <;> linarith [hadd]

theorem differentiableOn_criticalDifferentialLog :
    DifferentiableOn ℂ D.criticalDifferentialLog upperHalfPlaneSet := by
  intro z hz
  have hzpos : 0<z.im := hz
  have hlog (a : ℝ) : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w-(a : ℂ))) z :=
    (((hasDerivAt_id z).sub_const (a : ℂ)).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hzpos.ne')))).differentiableAt
  have hbase : DifferentiableAt ℂ Complex.log z := by simpa using hlog 0
  exact ((hbase.neg.div_const 2).add (DifferentiableAt.fun_sum fun j _ =>
    (hlog (D.criticalRoot j)).sub (((hlog (D.left j)).add (hlog (D.right j))).div_const 2))).differentiableWithinAt

def criticalDifferential (z : ℂ) : ℂ := Complex.exp (D.criticalDifferentialLog z)/2

theorem differentiableOn_criticalDifferential :
    DifferentiableOn ℂ D.criticalDifferential upperHalfPlaneSet :=
  D.differentiableOn_criticalDifferentialLog.cexp.div_const 2

theorem criticalDifferential_re_pos {z : ℂ} (hz : 0<z.im) :
    0<(D.criticalDifferential z).re := by
  have hcos : 0<Real.cos (D.criticalDifferentialLog z).im :=
    Real.cos_pos_of_mem_Ioo (by
      simpa only [neg_div] using D.criticalDifferentialLog_im_mem hz)
  have h : 0<(Complex.exp (D.criticalDifferentialLog z)).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) hcos
  simpa [criticalDifferential,Complex.div_re,Complex.normSq_ofNat] using half_pos h

def quasimomentumPrimitive (z : ℂ) : ℂ := wedgeIntegral I z D.criticalDifferential

theorem hasDerivAt_quasimomentumPrimitive {z : ℂ} (hz : 0<z.im) :
    HasDerivAt D.quasimomentumPrimitive (D.criticalDifferential z) z :=
  D.differentiableOn_criticalDifferential.hasDerivAt_wedgeIntegral_upperHalfPlane
    ⟨I,by simp⟩ hz

theorem differentiableOn_quasimomentumPrimitive :
    DifferentiableOn ℂ D.quasimomentumPrimitive upperHalfPlaneSet :=
  fun _ hz => (D.hasDerivAt_quasimomentumPrimitive hz).differentiableAt.differentiableWithinAt

theorem quasimomentumPrimitive_injOn : InjOn D.quasimomentumPrimitive upperHalfPlaneSet := by
  apply (convex_halfSpace_im_gt 0).injOn_of_re_mul_deriv_pos (1 : ℂ)
  intro z hz
  rw [RCLike.re_to_complex,(D.hasDerivAt_quasimomentumPrimitive hz).deriv,one_mul]
  exact D.criticalDifferential_re_pos hz

#print axioms criticalDifferentialLog_im
#print axioms criticalDifferentialLog_im_mem
#print axioms differentiableOn_criticalDifferentialLog
#print axioms differentiableOn_criticalDifferential
#print axioms criticalDifferential_re_pos
#print axioms hasDerivAt_quasimomentumPrimitive
#print axioms differentiableOn_quasimomentumPrimitive
#print axioms quasimomentumPrimitive_injOn

end Cantor.InverseSpectral.Realization.FiniteGapData
