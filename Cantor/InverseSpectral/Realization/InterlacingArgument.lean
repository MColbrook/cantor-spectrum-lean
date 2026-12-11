module

public import Cantor.InverseSpectral.Realization.CriticalFactorization
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exact argument bounds for disjoint interlacing gaps

Argument is strictly increasing with the real prevertex in the upper
half-plane. The total argument variation across finitely many ordered
disjoint gaps is less than pi minus the argument at zero.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Set
open scoped BigOperators

theorem hasDerivAt_arg_sub_real {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (z-(s : ℂ)).arg)
      (z.im/Complex.normSq (z-(t : ℂ))) t := by
  have hbase : HasDerivAt (fun s : ℝ => z-(s : ℂ)) (-1) t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
      Complex.ofRealCLM.hasDerivAt.const_sub z
  have hslit : z-(t : ℂ)∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hbase.clog_real hslit)
  convert h using 1
  · funext s
    exact (Complex.log_im _).symm
  · simp [neg_div,one_div,Complex.inv_im]

theorem strictMono_arg_sub_real {z : ℂ} (hz : 0<z.im) :
    StrictMono (fun t : ℝ => (z-(t : ℂ)).arg) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_arg_sub_real hz t).deriv]
  apply div_pos hz
  apply Complex.normSq_pos.mpr
  intro heq
  have him := congrArg Complex.im heq
  simp at him
  exact hz.ne' him

theorem arg_sub_real_mem_Ioo {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    (z-(t : ℂ)).arg∈Ioo 0 Real.pi := by
  have him : 0<(z-(t : ℂ)).im := by simpa using hz
  have hnonneg := Complex.arg_nonneg_iff.mpr him.le
  refine ⟨lt_of_le_of_ne hnonneg ?_,Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  intro heq
  have hsin := Complex.norm_mul_sin_arg (z-(t : ℂ))
  rw [← heq,Real.sin_zero,mul_zero] at hsin
  exact him.ne' hsin.symm

theorem sum_disjoint_increments_le {N : ℕ} (a b : Fin N → ℝ) (lower upper : ℝ)
    (hlu : lower≤upper) (hleft : ∀j, lower≤a j) (hright : ∀j, b j≤upper)
    (hsep : ∀i j, i<j → b i≤a j) :
    (∑j : Fin N, (b j-a j))≤upper-lower := by
  induction N generalizing lower upper with
  | zero => simpa using sub_nonneg.mpr hlu
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hp := ih (fun i => a i.castSucc) (fun i => b i.castSucc) lower (a (Fin.last N))
      (hleft _) (fun i => hleft _) (fun i => hsep _ _ (Fin.castSucc_lt_last i))
      (fun i j hij => hsep _ _ hij)
    linarith [hright (Fin.last N)]

theorem sum_disjoint_increments_lt {N : ℕ} (a b : Fin N → ℝ) (lower upper : ℝ)
    (hlu : lower<upper) (hleft : ∀j, lower≤a j) (hright : ∀j, b j<upper)
    (hsep : ∀i j, i<j → b i≤a j) :
    (∑j : Fin N, (b j-a j))<upper-lower := by
  cases N with
  | zero => simpa using sub_pos.mpr hlu
  | succ N =>
    rw [Fin.sum_univ_castSucc]
    have hp := sum_disjoint_increments_le
      (fun i : Fin N => a i.castSucc) (fun i : Fin N => b i.castSucc)
      lower (a (Fin.last N)) (hleft _) (fun i => hleft _)
      (fun i => hsep _ _ (Fin.castSucc_lt_last i)) (fun i j hij => hsep _ _ hij)
    linarith [hright (Fin.last N)]

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem sum_gap_arguments_lt {z : ℂ} (hz : 0<z.im) :
    (∑j : Fin N, ((z-(D.right j : ℂ)).arg-(z-(D.left j : ℂ)).arg))<Real.pi-z.arg := by
  exact sum_disjoint_increments_lt
    (fun j => (z-(D.left j : ℂ)).arg) (fun j => (z-(D.right j : ℂ)).arg)
    z.arg Real.pi (by simpa using (arg_sub_real_mem_Ioo hz 0).2)
    (fun j => by simpa using (strictMono_arg_sub_real hz).monotone (D.left_pos j).le)
    (fun j => (arg_sub_real_mem_Ioo hz (D.right j)).2)
    (fun i j hij => (strictMono_arg_sub_real hz).monotone (D.separated i j hij).le)

end FiniteGapData

#print axioms hasDerivAt_arg_sub_real
#print axioms strictMono_arg_sub_real
#print axioms arg_sub_real_mem_Ioo
#print axioms sum_disjoint_increments_le
#print axioms sum_disjoint_increments_lt
#print axioms FiniteGapData.sum_gap_arguments_lt

end Cantor.InverseSpectral.Realization
