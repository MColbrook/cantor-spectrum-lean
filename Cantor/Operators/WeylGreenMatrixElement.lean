module

public import Cantor.Operators.WeylGreenResolvent
public import Mathlib.MeasureTheory.Integral.Prod
import all Mathlib.Basic.Complex.Basic

/-!
# Actual Green matrix elements on continuous compact forcing

The piecewise Green kernel has the same sign as the actual (A-z)⁻¹ action.
Its row integral is proved to be the genuine action. Compact support gives
absolute integrability of the weighted double kernel; actual L² inner products
and Fubini identify it with the canonical scalar spectral resolvent.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped BoundedContinuousFunction InnerProductSpace

def weylGreenKernel (u du v dv : ℝ → ℂ) (p : ℝ×ℝ) : ℂ :=
  if p.2 ≤ p.1 then -(v p.1*u p.2/weylWronskian u du v dv)
  else -(u p.1*v p.2/weylWronskian u du v dv)

theorem integral_weylGreenKernel_forcing {u du v dv f : ℝ → ℂ}
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t)) (x : ℝ) :
    (∫ y : ℝ, weylGreenKernel u du v dv (x,y)*f y)=weylGreenAction u du v dv f x := by
  have hleft : Integrable (fun y => -(v x*u y/weylWronskian u du v dv)*f y) := by
    convert huf.const_mul (-v x/weylWronskian u du v dv) using 1
    funext y
    ring
  have hright : Integrable (fun y => -(u x*v y/weylWronskian u du v dv)*f y) := by
    convert hvf.const_mul (-u x/weylWronskian u du v dv) using 1
    funext y
    ring
  dsimp only [weylGreenKernel]
  simp_rw [ite_mul]
  change (∫ y : ℝ, (Iic x).piecewise
    (fun y => -(v x*u y/weylWronskian u du v dv)*f y)
    (fun y => -(u x*v y/weylWronskian u du v dv)*f y) y)=_
  rw [integral_piecewise measurableSet_Iic hleft.integrableOn hright.integrableOn]
  simp only [compl_Iic]
  have heq (a : ℂ) (w : ℝ → ℂ) (S : Set ℝ) :
      (∫ y in S, -(a*w y/weylWronskian u du v dv)*f y)=
        (-a/weylWronskian u du v dv)*(∫ y in S, w y*f y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by ring
  rw [heq,heq]
  dsimp only [weylGreenAction]
  ring

theorem integrable_weylGreenKernel_compact_forcing {u du v dv f : ℝ → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun p : ℝ×ℝ => star (f p.1)*weylGreenKernel u du v dv p*f p.2)
      (volume.prod volume) := by
  have hbar : HasCompactSupport (fun x => star (f x)) := hfs.comp_left (by simp : star (0:ℂ)=0)
  have hfu : Integrable (fun x => star (f x)*u x) :=
    (hf.star.mul hu).integrable_of_hasCompactSupport hbar.mul_right
  have hfv : Integrable (fun x => star (f x)*v x) :=
    (hf.star.mul hv).integrable_of_hasCompactSupport hbar.mul_right
  have huf : Integrable (fun x => u x*f x) :=
    (hu.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hvf : Integrable (fun x => v x*f x) :=
    (hv.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hLeft : Integrable (fun p : ℝ×ℝ =>
      -(star (f p.1)*v p.1*(u p.2*f p.2))/weylWronskian u du v dv) (volume.prod volume) :=
    (hfv.mul_prod huf).neg.div_const _
  have hRight : Integrable (fun p : ℝ×ℝ =>
      -(star (f p.1)*u p.1*(v p.2*f p.2))/weylWronskian u du v dv) (volume.prod volume) :=
    (hfu.mul_prod hvf).neg.div_const _
  have hPiece := Integrable.piecewise
    (s := {p : ℝ×ℝ | p.2 ≤ p.1})
    (measurableSet_le measurable_snd measurable_fst).nullMeasurableSet
    hLeft.integrableOn hRight.integrableOn
  apply hPiece.congr
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p.2 ≤ p.1 <;> simp [weylGreenKernel,Set.piecewise,hp] <;> ring

theorem neg_inner_resolvent_eq_weylGreenKernel (V : ℝ →ᵇ ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {u du v dv : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (((V x:ℂ)-z)*u x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hdv : ∀ x, HasDerivAt dv (((V x:ℂ)-z)*v x) x)
    (hW : weylWronskian u du v dv ≠ 0)
    (huLp : MemLp u 2 (volume.restrict (Iic 0)))
    (hvLp : MemLp v 2 (volume.restrict (Ioi 0)))
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (fL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) :
    -⟪fL,(schrodinger V).resolvent z fL⟫_ℂ =
      ∫ p : ℝ×ℝ, star (f p.1)*weylGreenKernel u du v dv p*f p.2 ∂(volume.prod volume) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have huf : Integrable (fun t => u t*f t) :=
    (huc.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hvf : Integrable (fun t => v t*f t) :=
    (hvc.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hGreen := weylGreenAction_eq_neg_resolvent_ae V hz hu hdu hv hdv hW huLp hvLp hf hfs fL hfae
  have hdouble := integrable_weylGreenKernel_compact_forcing (du := du) (dv := dv) huc hvc hf hfs
  calc
    _ = ⟪fL,-(schrodinger V).resolvent z fL⟫_ℂ := by rw [inner_neg_right]
    _ = ∫ x : ℝ, star (f x)*weylGreenAction u du v dv f x := by
      change (∫ x : ℝ, ⟪fL x, (-(schrodinger V).resolvent z fL : L2Space ℝ) x⟫_ℂ)=_
      apply integral_congr_ae
      filter_upwards [hfae,hGreen] with x hfx hGx
      rw [hfx,hGx]
      simp [RCLike.inner_apply,mul_comm]
    _ = ∫ x : ℝ, ∫ y : ℝ, star (f x)*weylGreenKernel u du v dv (x,y)*f y := by
      congr 1
      funext x
      rw [← integral_weylGreenKernel_forcing huf hvf x,← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => by ring
    _ = _ := (integral_prod _ hdouble).symm

end Cantor.Operators

#print axioms Cantor.Operators.integral_weylGreenKernel_forcing
#print axioms Cantor.Operators.integrable_weylGreenKernel_compact_forcing
#print axioms Cantor.Operators.neg_inner_resolvent_eq_weylGreenKernel
