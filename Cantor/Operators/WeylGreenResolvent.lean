module

public import Cantor.Operators.WeylGreenLp
public import Cantor.Operators.ResolventIdentification

/-!
# Actual nonreal Schrödinger Green action on all continuous compact forcing

Two genuine C² solutions with the appropriate half-line L² properties and
nonzero initial Wronskian give the actual Green action. Its value is in L²
by the proved tail argument, and its second derivative is in L² by the
inhomogeneous equation and bounded real potential. The genuine maximal H²
domain and actual self-adjoint off-real inverse identify it with -(z-A)⁻¹.
No global exponential kernel bound or operator inverse hypothesis is used.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped BoundedContinuousFunction

theorem weylGreenAction_eq_neg_resolvent_ae (V : ℝ →ᵇ ℝ) {z : ℂ} (hz : z.im ≠ 0)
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
    (-(schrodinger V).resolvent z fL : L2Space ℝ) =ᵐ[volume]
      weylGreenAction u du v dv f := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have huf : Integrable (fun t => u t*f t) :=
    (huc.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hvf : Integrable (fun t => v t*f t) :=
    (hvc.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  let G := weylGreenAction u du v dv f
  let D := weylGreenDerivative u du v dv f
  have hGd : ∀ x, HasDerivAt G (D x) x := hasDerivAt_weylGreenAction hu hv hf huf hvf
  have hGdd : ∀ x, HasDerivAt D (((V x:ℂ)-z)*G x-f x) x :=
    hasDerivAt_weylGreenDerivative hu hdu hv hdv hW hf huf hvf
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hGd x).continuousAt
  have hGmem : MemLp G 2 volume :=
    memLp_weylGreenAction_of_compact_forcing hfs huf hvf huLp hvLp hGc
  let greenL2 : L2Space ℝ := hGmem.toLp G
  have hGae : (greenL2 : ℝ → ℂ) =ᵐ[volume] G := by
    change (hGmem.toLp G : ℝ → ℂ) =ᵐ[volume] G
    exact hGmem.coeFn_toLp
  let secondL2 : L2Space ℝ := potentialOp V greenL2-z • greenL2-fL
  have hHae : secondL2 =ᵐ[volume] fun x => ((V x:ℂ)-z)*G x-f x := by
    filter_upwards [Lp.coeFn_sub (potentialOp V greenL2-z • greenL2) fL,
      Lp.coeFn_sub (potentialOp V greenL2) (z • greenL2),Lp.coeFn_smul z greenL2,
      potentialOp_ae V greenL2,hGae,hfae] with x hsub1 hsub2 hsmul hpot hGx hfx
    simp only [secondL2,hsub1,Pi.sub_apply,hsub2,hsmul,Pi.smul_apply,hpot,hGx,hfx,smul_eq_mul]
    ring
  have hHc : Continuous (fun x => ((V x:ℂ)-z)*G x-f x) :=
    (((Complex.continuous_ofReal.comp V.continuous).sub continuous_const).mul hGc).sub hf
  have hresolve : greenL2 = -(schrodinger V).resolvent z fL := by
    apply classical_eq_neg_schrodinger_resolvent V hGd hGdd hHc greenL2 secondL2 fL hGae hHae hz
    dsimp only [secondL2]
    abel
  simpa only [hresolve] using hGae

end Cantor.Operators

#print axioms Cantor.Operators.weylGreenAction_eq_neg_resolvent_ae
