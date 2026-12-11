module

public import Cantor.InverseSpectral.Realization.Boundary.LocalMartinHolder
public import Cantor.InverseSpectral.Realization.Boundary.MartinSpectralIdentification
public import TauCeti.Analysis.Complex.BorelCaratheodory
import all Mathlib.Basic.Complex.Basic

/-! # Actual spectral derivative bounds from the proved Martin Holder modulus

The genuine Borel--Caratheodory derivative theorem is applied to
-i(Theta-Theta(w)) on the actual upper-half-plane ball of radius Im(w)/2.
Its real part is the increment of the actual Holder Martin function.
This gives an integrable-height derivative bound for the actual limiting
spectral map; no boundary derivative or continuation is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators NNReal

theorem norm_deriv_le_of_holder_imaginary {Theta : ℂ→ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet) {M : ℂ→ℝ}
    (hIm : ∀z∈upperHalfPlaneSet,(Theta z).im=M z)
    {c R : ℝ} {C alpha : ℝ≥0} (hHolder : HolderOnWith C alpha M (ball (c:ℂ) R))
    {w : ℂ} (hw : 0<w.im) (hnear : ‖w-(c:ℂ)‖<R/2) :
    ‖deriv Theta w‖≤8*C*w.im^((alpha:ℝ)-1) := by
  let rho : ℝ := w.im/2
  have hrho : 0<rho := half_pos hw
  have hy : w.im≤‖w-(c:ℂ)‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hw] using
      Complex.abs_im_le_norm (w-(c:ℂ))
  have hwS : w∈ball (c:ℂ) R := by
    rw [mem_ball,dist_eq_norm]
    linarith [norm_nonneg (w-(c:ℂ))]
  have hsubH : ball w rho⊆upperHalfPlaneSet := by
    intro u hu
    have hdist : ‖u-w‖<rho := by simpa only [mem_ball,dist_eq_norm] using! hu
    have him := Complex.abs_im_le_norm (u-w)
    rw [Complex.sub_im,abs_le] at him
    change 0<u.im
    dsimp only [rho] at hdist
    linarith [him.1]
  have hsubS : ball w rho⊆ball (c:ℂ) R := by
    intro u hu
    have hdist : ‖u-w‖<rho := by simpa only [mem_ball,dist_eq_norm] using! hu
    have htri := norm_add_le (u-w) (w-(c:ℂ))
    rw [sub_add_sub_cancel] at htri
    rw [mem_ball,dist_eq_norm]
    dsimp only [rho] at hdist
    linarith
  let g : ℂ→ℂ := fun u => -I*(Theta u-Theta w)
  have hg : DifferentiableOn ℂ g (ball w rho) :=
    (differentiableOn_const (-I)).mul ((hTheta.mono hsubH).sub_const (Theta w))
  have hgzero : g w=0 := by simp [g]
  have hgre : ∀u∈ball w rho,(g u).re≤C*rho^(alpha:ℝ) := by
    intro u hu
    have him : (g u).re=M u-M w := by
      simp [g,Complex.mul_re,Complex.sub_im,hIm u (hsubH hu),hIm w hw]
    rw [him]
    exact (le_abs_self _).trans (by
      simpa only [Real.dist_eq] using hHolder.dist_le_of_le (hsubS hu) hwS
        (show dist u w≤rho from (mem_ball.mp hu).le))
  have hbc := Complex.norm_deriv_le_of_forall_mem_ball_re_le hg hgzero hgre
    (z:=w) (by simpa using hrho)
  have hgd : HasDerivAt g (-I*deriv Theta w) w :=
    (((hTheta.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt.sub_const
      (Theta w)).const_mul (-I))
  rw [hgd.deriv,norm_mul,norm_neg,norm_I,one_mul,sub_self,norm_zero,add_zero,sub_zero] at hbc
  have hcoef : 4*rho/rho^2=8/w.im := by
    dsimp only [rho]
    field_simp
    ring
  rw [hcoef] at hbc
  calc
    ‖deriv Theta w‖≤(8/w.im)*(C*rho^(alpha:ℝ)) := hbc
    _≤(8/w.im)*(C*w.im^(alpha:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hw.le)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrho.le (by dsimp [rho];linarith)
        alpha.property) C.property
    _=8*C*w.im^((alpha:ℝ)-1) := by
      rw [Real.rpow_sub_one hw.ne']
      ring

theorem exists_actual_spectral_derivative_boundary_bound {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet) :
    ∃alpha : ℝ,0<alpha ∧ alpha<1 ∧ ∀c∈E,∃C : ℝ,0<C ∧
      ∀z∈ball (c:ℂ) (1/16)∩upperHalfPlaneSet,‖deriv Theta z‖≤C*z.im^(alpha-1) := by
  obtain ⟨alpha,halpha,halpha1,hHolder⟩ := actual_infiniteMartin_locally_holder_at_original
    hE hmin hU enum D labels ha hb hG hk hk1 hden
  refine ⟨alpha,halpha,halpha1,fun c hc => ?_⟩
  obtain ⟨C,hC⟩ := hHolder c hc
  refine ⟨8*C+1,by positivity,fun z hz => ?_⟩
  have hbound := norm_deriv_le_of_holder_imaginary hTheta
    (fun z hz => (infiniteMartin_eq_im_spectral_limit enum D labels ha hb hG hs hconv hz).symm)
    hC hz.2 (by simpa only [mem_ball,dist_eq_norm,show ((1/8:ℝ)/2)=1/16 by norm_num] using hz.1)
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hz.2.le _))

#print axioms norm_deriv_le_of_holder_imaginary
#print axioms exists_actual_spectral_derivative_boundary_bound

end Cantor.InverseSpectral.Realization.Boundary
