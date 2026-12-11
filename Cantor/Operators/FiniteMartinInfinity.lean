module

public import Cantor.Operators.CompactCauchyTail
public import Cantor.Operators.RaySquareRoot
public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartin

/-! # Actual additive planar normalization of the finite Martin function

Compact support of the genuine Pick measure gives decay at planar
infinity. Exterior real points are treated using actual real boundary
values, so no lower bound on the imaginary part is imposed. Folding and
the actual square root transfer this to the physical Martin function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem sqrt_re_nonneg (z : ℂ) : 0≤(Complex.sqrt z).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem sqrt_im_nonneg_of_im_nonneg {z : ℂ} (hz : 0≤z.im) : 0≤(Complex.sqrt z).im := by
  rw [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt hz]
  exact Real.sqrt_nonneg _

theorem tendsto_sqrt_upperFold_cobounded :
    Tendsto (fun z=>Complex.sqrt (upperFold z)) (cobounded ℂ) (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (b^2)] with z hz
  have hfold : ‖upperFold z‖=‖z‖ := by
    by_cases him : 0≤z.im
    · rw [upperFold_of_im_nonneg him]
    · rw [upperFold_of_im_nonpos (le_of_not_ge him),norm_conj]
  have hsq : ‖Complex.sqrt (upperFold z)‖^2=‖z‖ := by
    have hs : (Complex.sqrt (upperFold z))^2=upperFold z :=
      Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
    rw [←norm_pow,hs,hfold]
  nlinarith [norm_nonneg (Complex.sqrt (upperFold z))]

def freeMartin (z : ℂ) : ℝ := (Complex.sqrt (upperFold z)).im

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_finitePickLift_im_sub_im_cobounded :
    Tendsto (fun w=>(D.finitePickLift w).im-w.im)
      (cobounded ℂ⊓𝓟 {w : ℂ | 0≤w.im}) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have h := Metric.tendsto_nhds.mp D.tendsto_finitePickLift_sub_id_cobounded epsilon hepsilon
  change ∀ᶠw in cobounded ℂ⊓𝓟 upperHalfPlaneSet,dist (D.finitePickLift w-w) 0<epsilon at h
  rw [eventually_inf_principal] at h
  rw [eventually_inf_principal]
  filter_upwards [h,tendsto_norm_cobounded_atTop.eventually_gt_atTop D.pickSupportRadius]
    with w hw hnorm hwclosed
  by_cases hwpos : 0<w.im
  · have hε : ‖D.finitePickLift w-w‖<epsilon := by simpa only [dist_zero_right] using hw hwpos
    simpa only [Real.dist_eq,Complex.dist_eq,sub_zero,Complex.sub_im] using
      (Complex.abs_im_le_norm (D.finitePickLift w-w)).trans_lt hε
  · have hwim : w.im=0 := le_antisymm (le_of_not_gt hwpos) hwclosed
    have hwreal : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [hwim])
    have hreal := D.finitePickLift_real_exterior (x:=w.re) (by
      rw [hwreal,Complex.norm_real,Real.norm_eq_abs] at hnorm
      exact hnorm.le)
    rw [hwreal,hreal]
    simpa using hepsilon

theorem tendsto_finiteMartin_sub_freeMartin :
    Tendsto (fun z=>D.finiteMartin z-freeMartin z) (cobounded ℂ) (𝓝 0) := by
  have hroot : Tendsto (fun z=>Complex.sqrt (upperFold z)) (cobounded ℂ)
      (cobounded ℂ⊓𝓟 {w : ℂ | 0≤w.im}) := by
    apply tendsto_inf.mpr
    refine ⟨tendsto_sqrt_upperFold_cobounded,?_⟩
    apply tendsto_principal.mpr
    exact Filter.Eventually.of_forall (fun z=>sqrt_im_nonneg_of_im_nonneg (upperFold_im_nonneg z))
  have h := D.tendsto_finitePickLift_im_sub_im_cobounded.comp hroot
  convert! h using 1
  funext z
  dsimp only [Function.comp_apply,finiteMartin,evenImaginaryExtension,freeMartin]
  rw [D.finitePickLift_of_re_nonneg (sqrt_re_nonneg _)]
  have hs : (Complex.sqrt (upperFold z))^2=upperFold z :=
    Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  rw [hs]

#print axioms Cantor.Operators.sqrt_re_nonneg
#print axioms Cantor.Operators.sqrt_im_nonneg_of_im_nonneg
#print axioms Cantor.Operators.tendsto_sqrt_upperFold_cobounded
#print axioms tendsto_finitePickLift_im_sub_im_cobounded
#print axioms tendsto_finiteMartin_sub_freeMartin

end Cantor.InverseSpectral.Realization.FiniteGapData
