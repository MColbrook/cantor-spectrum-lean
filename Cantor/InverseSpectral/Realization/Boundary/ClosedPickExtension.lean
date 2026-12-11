module

public import Cantor.InverseSpectral.Realization.Boundary.PickLimitOrder
public import Cantor.InverseSpectral.Realization.Boundary.ClosedSpectralRoot
public import Mathlib.Topology.Piecewise
import all Mathlib.Basic.Complex.Basic

/-! # A genuine continuous closed-half-plane Pick lift

The continuous physical spectral map supplies the positive-side square
pullback. Its purely imaginary negative-axis values make the reflected
branches agree on the imaginary axis. Closed-set pasting proves full
closed-half-plane continuity, including the origin. On the open half-plane
this is the actual constructed Pick limit, by its proved reflection law.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane TauCeti
open scoped ComplexConjugate Topology

theorem spectralPrincipalRoot_sq_of_re_pos {w : ℂ} (hre : 0<w.re) :
    spectralPrincipalRoot (w^2)=w := by
  have hw : w≠0 := by intro heq; simp [heq] at hre
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hp := Complex.cpow_nat_mul' (x:=w) (n:=2)
    (by norm_num;linarith [harg.1]) (by norm_num;linarith [harg.2]) ((1/2:ℝ):ℂ)
  norm_num at hp
  rw [←sqrt_eq_spectralPrincipalRoot (pow_ne_zero 2 hw),Complex.sqrt]
  simpa using hp.symm

def closedPickExtension (A : ℂ→ℂ) : ℂ→ℂ :=
  lineSchwarzReflection 0 (-I) 0 I (fun w => A (w^2))

theorem closedPickExtension_of_re_nonneg (A : ℂ→ℂ) {w : ℂ} (hw : 0≤w.re) :
    closedPickExtension A w=A (w^2) := by
  rw [closedPickExtension,vertical_schwarzReflection,if_pos hw]

theorem closedPickExtension_of_re_nonpos {A : ℂ→ℂ}
    (haxis : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0) {w : ℂ} (hw : w.re≤0) :
    closedPickExtension A w= -conj (A ((-conj w)^2)) := by
  rcases eq_or_lt_of_le hw with hw | hw
  · have href : -conj w=w := by apply Complex.ext <;> simp [hw]
    rw [href,closedPickExtension_of_re_nonneg A hw.ge]
    have hsq : w^2=(-(w.im^2):ℝ) := by
      apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hw]
    have hr : (A (w^2)).re=0 := by
      rw [hsq]
      exact haxis (-(w.im^2)) (neg_nonpos.mpr (sq_nonneg _))
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg]
    linarith
  · rw [closedPickExtension,vertical_schwarzReflection,if_neg (not_le_of_gt hw)]

theorem continuousOn_closedPickExtension {A : ℂ→ℂ}
    (hA : ContinuousOn A {z : ℂ|0≤z.im})
    (haxis : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0) :
    ContinuousOn (closedPickExtension A) {z : ℂ|0≤z.im} := by
  let R : Set ℂ := {z | 0≤z.im ∧ 0≤z.re}
  let L : Set ℂ := {z | 0≤z.im ∧ z.re≤0}
  have hR : IsClosed R := (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_const Complex.continuous_re)
  have hL : IsClosed L := (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hcR : ContinuousOn (closedPickExtension A) R := by
    apply (hA.comp (continuous_pow 2).continuousOn ?_).congr
      (fun (z : ℂ) (hz : z∈R) => closedPickExtension_of_re_nonneg A hz.2)
    intro z hz
    change 0≤(z^2).im
    simpa only [pow_two,Complex.mul_im] using
      add_nonneg (mul_nonneg hz.2 hz.1) (mul_nonneg hz.1 hz.2)
  have hcL : ContinuousOn (closedPickExtension A) L := by
    have hp : ContinuousOn (fun z : ℂ => A ((-conj z)^2)) L := by
      apply hA.comp (by fun_prop : Continuous (fun z : ℂ => (-conj z)^2)).continuousOn
      intro z hz
      change 0≤((-conj z)^2).im
      simp only [pow_two,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,
        Complex.conj_im,neg_neg]
      exact add_nonneg (mul_nonneg (neg_nonneg.mpr hz.2) hz.1)
        (mul_nonneg hz.1 (neg_nonneg.mpr hz.2))
    exact (hp.conj.neg).congr (fun z hz => closedPickExtension_of_re_nonpos haxis hz.2)
  have hunion : R∪L={z : ℂ|0≤z.im} := by
    ext z
    constructor
    · rintro (hz|hz) <;> exact hz.1
    · intro hz
      rcases le_total 0 z.re with hr | hr
      · exact Or.inl ⟨hz,hr⟩
      · exact Or.inr ⟨hz,hr⟩
  rw [←hunion]
  exact hcR.union_of_isClosed hcL hR hL

theorem closedPickExtension_eq_pick_limit {A F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
    (haxis : ∀y : ℝ,0<y → F ((y:ℂ)*I)=A (((-(y^2):ℝ):ℂ)))
    (href : ∀w∈upperHalfPlaneSet,F (-conj w)= -conj (F w))
    {w : ℂ} (hw : 0<w.im) : closedPickExtension A w=F w := by
  rcases lt_trichotomy w.re 0 with hre | hre | hre
  · rw [closedPickExtension,vertical_schwarzReflection,if_neg (not_le_of_gt hre)]
    have hr : 0<(-conj w).re := by simpa using hre
    have him : 0<((-conj w)^2).im := by
      simp only [pow_two,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,
        Complex.conj_im,neg_neg]
      exact add_pos (mul_pos (neg_pos.mpr hre) hw) (mul_pos hw (neg_pos.mpr hre))
    rw [hpull him,Function.comp_apply,spectralPrincipalRoot_sq_of_re_pos hr]
    simpa using congrArg (fun z : ℂ => -conj z) (href w hw)
  · rw [closedPickExtension_of_re_nonneg A hre.ge]
    have heq : w=(w.im:ℂ)*I := by apply Complex.ext <;> simp [hre]
    rw [heq]
    have hsq : ((w.im:ℂ)*I)^2=((-(w.im^2):ℝ):ℂ) := by simp [mul_pow]
    rw [hsq]
    exact (haxis w.im hw).symm
  · rw [closedPickExtension_of_re_nonneg A hre.le]
    have him : 0<(w^2).im := by
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hre hw) (mul_pos hw hre)
    rw [hpull him,Function.comp_apply,spectralPrincipalRoot_sq_of_re_pos hre]

#print axioms spectralPrincipalRoot_sq_of_re_pos
#print axioms closedPickExtension_of_re_nonneg
#print axioms closedPickExtension_of_re_nonpos
#print axioms continuousOn_closedPickExtension
#print axioms closedPickExtension_eq_pick_limit

end Cantor.InverseSpectral.Realization.Boundary
