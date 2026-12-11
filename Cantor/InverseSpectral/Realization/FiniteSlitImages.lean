module

public import Cantor.InverseSpectral.Realization.FiniteCombData
import all Mathlib.Basic.Complex.Basic

/-! # Exact images of the actual finite gap slits -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteBoundary_edge_increment {p q x y : ℝ}
    (hfree : ∀u : Option (Fin N × Fin 3), D.criticalPrevertex u∉Ioo p q)
    (hx : x∈Icc p q) (hy : y∈Icc p q) (hyx : y≤x) :
    ∃r : ℝ, 0≤r ∧ D.finiteQuasimomentumBoundary x-D.finiteQuasimomentumBoundary y=
      (r : ℂ)*Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent p*I) := by
  let B : ℝ → ℂ := schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩
  have hinc := schwarzChristoffelBoundary_sub_eq_norm_mul D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (fun u _ => hfree u)
    (D.criticalExponent_sum_gt p) (D.criticalExponent_sum_gt q) hx hy hyx
  refine ⟨‖B x-B y‖/2,div_nonneg (norm_nonneg _) (by norm_num),?_⟩
  change (B x/2-D.quasimomentumBoundary 0)-(B y/2-D.quasimomentumBoundary 0)=
    ((‖B x-B y‖/2 : ℝ) : ℂ)*Complex.exp
      (schwarzChristoffelEdgeAngle D.criticalPrevertex D.criticalExponent p*I)
  push_cast
  dsimp only [B] at hinc ⊢
  linear_combination hinc/2

theorem finiteBoundary_left_increment (j : Fin N) {x y : ℝ}
    (hx : x∈Icc (D.left j) (D.criticalRoot j))
    (hy : y∈Icc (D.left j) (D.criticalRoot j)) (hyx : y≤x) :
    ∃r : ℝ, 0≤r ∧ D.finiteQuasimomentumBoundary x-D.finiteQuasimomentumBoundary y=(r : ℂ)*I := by
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_edge_increment (D.criticalPrevertex_free_left j) hx hy hyx
  rw [D.criticalEdgeAngle_left j ⟨le_rfl,(D.criticalRoot_mem j).1⟩] at heq
  have he : Complex.exp ((Real.pi/2 : ℝ)*I)=I := by rw [Complex.exp_mul_I];simp
  rw [he] at heq
  exact ⟨r,hr,heq⟩

theorem finiteBoundary_right_increment (j : Fin N) {x y : ℝ}
    (hx : x∈Icc (D.criticalRoot j) (D.right j))
    (hy : y∈Icc (D.criticalRoot j) (D.right j)) (hyx : y≤x) :
    ∃r : ℝ, 0≤r ∧ D.finiteQuasimomentumBoundary x-D.finiteQuasimomentumBoundary y=(r : ℂ)*(-I) := by
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_edge_increment (D.criticalPrevertex_free_right j) hx hy hyx
  rw [D.criticalEdgeAngle_right j ⟨le_rfl,(D.criticalRoot_mem j).2⟩] at heq
  have he : Complex.exp ((-Real.pi/2 : ℝ)*I)= -I := by rw [Complex.exp_mul_I];simp [neg_div]
  rw [he] at heq
  exact ⟨r,hr,heq⟩

theorem finiteBoundary_mem_slit (j : Fin N) {x : ℝ}
    (hx : x∈Icc (D.left j) (D.right j)) :
    (D.finiteQuasimomentumBoundary x).re=D.finiteSlitBase j ∧
      0≤(D.finiteQuasimomentumBoundary x).im ∧
      (D.finiteQuasimomentumBoundary x).im≤D.finiteSlitHeight j := by
  by_cases hxc : x≤D.criticalRoot j
  · have hxx : x∈Icc (D.left j) (D.criticalRoot j) := ⟨hx.1,hxc⟩
    have haa : D.left j∈Icc (D.left j) (D.criticalRoot j) := ⟨le_rfl,(D.criticalRoot_mem j).1.le⟩
    have hcc : D.criticalRoot j∈Icc (D.left j) (D.criticalRoot j) := ⟨(D.criticalRoot_mem j).1.le,le_rfl⟩
    obtain ⟨r,hr,hlo⟩ := D.finiteBoundary_left_increment j hxx haa hx.1
    obtain ⟨s,hs,hhi⟩ := D.finiteBoundary_left_increment j hcc hxx hxc
    rw [D.finiteBoundary_left] at hlo
    rw [D.finiteBoundary_critical] at hhi
    have hRe := congrArg Complex.re hlo
    have hIm := congrArg Complex.im hlo
    have hImUpper := congrArg Complex.im hhi
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] at hRe hIm hImUpper
    exact ⟨by linarith,by linarith,by linarith⟩
  · have hcx : D.criticalRoot j≤x := (lt_of_not_ge hxc).le
    have hxx : x∈Icc (D.criticalRoot j) (D.right j) := ⟨hcx,hx.2⟩
    have hbb : D.right j∈Icc (D.criticalRoot j) (D.right j) := ⟨(D.criticalRoot_mem j).2.le,le_rfl⟩
    have hcc : D.criticalRoot j∈Icc (D.criticalRoot j) (D.right j) := ⟨le_rfl,(D.criticalRoot_mem j).2.le⟩
    obtain ⟨r,hr,hlo⟩ := D.finiteBoundary_right_increment j hbb hxx hx.2
    obtain ⟨s,hs,hhi⟩ := D.finiteBoundary_right_increment j hxx hcc hcx
    rw [D.finiteBoundary_right] at hlo
    rw [D.finiteBoundary_critical] at hhi
    have hRe := congrArg Complex.re hlo
    have hIm := congrArg Complex.im hlo
    have hImUpper := congrArg Complex.im hhi
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,
      zero_add,mul_neg,neg_zero] at hRe hIm hImUpper
    exact ⟨by linarith,by linarith,by linarith⟩

theorem finiteBoundary_gap_image (j : Fin N) :
    D.finiteQuasimomentumBoundary '' Icc (D.left j) (D.right j)=
      {z : ℂ | z.re=D.finiteSlitBase j ∧ 0≤z.im ∧ z.im≤D.finiteSlitHeight j} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact D.finiteBoundary_mem_slit j hx
  · intro hz
    have hc : ContinuousOn (fun x => (D.finiteQuasimomentumBoundary x).im)
        (Icc (D.left j) (D.criticalRoot j)) :=
      (Complex.continuous_im.comp D.continuous_finiteQuasimomentumBoundary).continuousOn
    have hval : z.im∈Icc (D.finiteQuasimomentumBoundary (D.left j)).im
        (D.finiteQuasimomentumBoundary (D.criticalRoot j)).im := by
      simpa only [D.finiteBoundary_left,D.finiteBoundary_critical,Complex.ofReal_im,
        Complex.add_im,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,
        one_mul,mul_one,mul_zero,zero_add,add_zero,Set.mem_Icc] using hz.2
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc (D.criticalRoot_mem j).1.le hc hval
    have hxgap : x∈Icc (D.left j) (D.right j) := ⟨hx.1,hx.2.trans (D.criticalRoot_mem j).2.le⟩
    refine ⟨x,hxgap,?_⟩
    apply Complex.ext
    · exact (D.finiteBoundary_mem_slit j hxgap).1.trans hz.1.symm
    · exact hxz

#print axioms finiteBoundary_edge_increment
#print axioms finiteBoundary_left_increment
#print axioms finiteBoundary_right_increment
#print axioms finiteBoundary_mem_slit
#print axioms finiteBoundary_gap_image

end Cantor.InverseSpectral.Realization.FiniteGapData
