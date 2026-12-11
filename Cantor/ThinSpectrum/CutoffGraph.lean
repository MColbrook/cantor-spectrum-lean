module

public import Cantor.ThinSpectrum.HillBridge
public import Cantor.ThinSpectrum.ClassicalGraph
public import Mathlib.Tactic.FunProp

/-!
# Actual compact cutoff vectors and their Schrödinger residual

Multiplying a genuine Hill/Schrödinger solution by a compact C² cutoff produces
an element of the actual H² operator domain. Its actual L² residual is the
ordinary product-rule expression phi'' w + 2 phi' w'.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators
open scoped BoundedContinuousFunction ENNReal

theorem exists_cutoff_domain_vector (V : ℝ →ᵇ ℝ) {E : ℝ} {w : ℝ → ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w)
    {phi dphi ddphi : ℝ → ℂ} (hphic : Continuous phi) (hdphic : Continuous dphi)
    (hddphic : Continuous ddphi) (hphicompact : HasCompactSupport phi)
    (hdphi : ∀ x, HasDerivAt phi (dphi x) x) (hddphi : ∀ x, HasDerivAt dphi (ddphi x) x) :
    ∃ u : (schrodinger V).domain,
      (u : L2Space ℝ) =ᵐ[volume] (fun x => phi x*w x) ∧
      ((E:ℂ) • (u : L2Space ℝ)-schrodinger V u) =ᵐ[volume]
        (fun x => ddphi x*w x+2*dphi x*deriv w x) := by
  let f : ℝ → ℂ := phi*w
  let g : ℝ → ℂ := dphi*w+phi*deriv w
  let h : ℝ → ℂ := fun x => ddphi x*w x+2*dphi x*deriv w x+
    phi x*(-((E:ℂ)+(-V x:ℝ))*w x)
  have hwc : Continuous w := hw.continuous
  have hwdc : Continuous (deriv w) := hw.continuous_deriv
  have hfc : Continuous f := hphic.mul hwc
  have hgc : Continuous g := (hdphic.mul hwc).add (hphic.mul hwdc)
  have hhc : Continuous h := by dsimp [h]; fun_prop
  have hdf : ∀ x, HasDerivAt f (g x) x := fun x => (hdphi x).mul (hw.hasDerivAt x)
  have hdg : ∀ x, HasDerivAt g (h x) x := by
    intro x
    have hd := ((hddphi x).mul (hw.hasDerivAt x)).add
      ((hdphi x).mul (hw.hasDerivAt_deriv x))
    change HasDerivAt (dphi*w+phi*deriv w)
      (ddphi x*w x+2*dphi x*deriv w x+phi x*(-((E:ℂ)+(-V x:ℝ))*w x)) x
    convert hd using 1
    ring
  have hfcompact : HasCompactSupport f := hphicompact.mul_right
  have hgderiv : g=deriv f := funext fun x => (hdf x).deriv.symm
  have hhderiv : h=deriv g := funext fun x => (hdg x).deriv.symm
  have hgcompact : HasCompactSupport g := by rw [hgderiv]; exact hfcompact.deriv
  have hhcompact : HasCompactSupport h := by rw [hhderiv]; exact hgcompact.deriv
  have hfmem : MemLp f 2 volume := hfc.memLp_of_hasCompactSupport hfcompact
  have hhmem : MemLp h 2 volume := hhc.memLp_of_hasCompactSupport hhcompact
  let fL : L2Space ℝ := hfmem.toLp f
  let hL : L2Space ℝ := hhmem.toLp h
  have hfae : fL =ᵐ[volume] f := hfmem.coeFn_toLp
  have hhae : hL =ᵐ[volume] h := hhmem.coeFn_toLp
  obtain ⟨hfdom,hgraph⟩ :=
    classical_compact_schrodinger_graph V hfc hgc hhc hfcompact hdf hdg fL hL hfae hhae
  refine ⟨⟨fL,hfdom⟩,hfae,?_⟩
  change ((E:ℂ) • fL-schrodinger V ⟨fL,hfdom⟩) =ᵐ[volume] _
  rw [hgraph]
  filter_upwards [Lp.coeFn_sub ((E:ℂ) • fL) (-hL+potentialOp V fL),
    Lp.coeFn_smul (E:ℂ) fL,Lp.coeFn_add (-hL) (potentialOp V fL),Lp.coeFn_neg hL,
    potentialOp_ae V fL,hfae,hhae] with x hsub hsmul hadd hneg hpot hfx hhx
  simp only [hsub,Pi.sub_apply,hsmul,Pi.smul_apply,hadd,Pi.add_apply,hneg,Pi.neg_apply,
    hpot,hfx,hhx,smul_eq_mul]
  dsimp [f,h]
  simp only [Complex.ofReal_neg]
  ring

#print axioms exists_cutoff_domain_vector

end Cantor.ThinSpectrum
