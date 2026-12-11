module

public import Cantor.ThinSpectrum.GreenKernel
public import Cantor.ThinSpectrum.KernelOperator
public import Cantor.ThinSpectrum.DenseResolvent

/-!
# The actual Schrödinger Green resolvent

Actual exponential bounds on two independent Hill solutions produce a bounded
Bochner-integral operator on L². Its classical equation is proved on dense
continuous compactly supported forcing terms, then extended by the actual
closed graph. Symmetry supplies the second inverse identity.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators
open scoped BoundedContinuousFunction

theorem exists_hillGreen_resolvent (V : ℝ →ᵇ ℝ) {E : ℝ} {u v : ℝ → ℂ}
    (hu : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) u)
    (hv : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) v)
    (hW : hillWronskian u v≠0) {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hbound : ∀ s t : ℝ,
      ‖v t*u s‖ ≤ K*Real.exp (-c*(t-s)) ∧
      ‖deriv v t*u s‖ ≤ K*Real.exp (-c*(t-s)) ∧
      ‖v t*deriv u s‖ ≤ K*Real.exp (-c*(t-s))) :
    ∃ R : L2Space ℝ →L[ℂ] L2Space ℝ, IsResolventAt (schrodinger V) (E:ℂ) R := by
  let k := hillGreenKernel u v
  let dk := hillGreenDKernel u v
  let C := K/‖hillWronskian u v‖
  have hC : 0 ≤ C := div_nonneg hK.le (norm_nonneg _)
  have hk : StronglyMeasurable k := stronglyMeasurable_hillGreenKernel hu.continuous hv.continuous
  have hdk : StronglyMeasurable dk := stronglyMeasurable_hillGreenDKernel
    hu.continuous hv.continuous_deriv hu.continuous_deriv hv.continuous
  have hkb : ∀ x y, ‖k (x,y)‖ ≤ C*Real.exp (-(c*|x-y|)) :=
    hillGreenKernel_bound (fun s t => (hbound s t).1)
  have hdkb : ∀ x y, ‖dk (x,y)‖ ≤ C*Real.exp (-(c*|x-y|)) :=
    hillGreenDKernel_bound (fun s t => (hbound s t).2)
  let R := exponentialKernelOperator hk hc hC hkb
  have hSA := schrodinger_isSelfAdjoint ℝ V
  have hsym : (schrodinger V).IsFormalAdjoint (schrodinger V) := by
    have hs := (schrodinger V).adjoint_isFormalAdjoint hSA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hSA] at hs
  refine ⟨R,isResolventAt_of_dense_right_inverse (schrodinger V) E
    (schrodinger_isClosed ℝ V) hsym R
    (Lp.dense_setOf_continuous_hasCompactSupport (p := 2) (μ := volume)
      (E := ℂ) ENNReal.ofNat_ne_top) ?_⟩
  intro f hf
  obtain ⟨f0,hfc,hfs,hfae⟩ := hf
  have huf : Integrable (fun t => u t*f0 t) :=
    (hu.continuous.mul hfc).integrable_of_hasCompactSupport hfs.mul_left
  have hvf : Integrable (fun t => v t*f0 t) :=
    (hv.continuous.mul hfc).integrable_of_hasCompactSupport hfs.mul_left
  have hkeq (j : ℝ × ℝ → ℂ) : kernelIntegral j f=kernelIntegral j f0 := by
    funext x
    apply integral_congr_ae
    filter_upwards [hfae] with y hy
    rw [hy]
  have hGa : R f =ᵐ[volume] hillGreen u v f0 := by
    have hh := exponentialKernelOperator_ae hk hc hC hkb f
    rw [hkeq k,kernelIntegral_hillGreenKernel huf hvf] at hh
    exact hh
  let dL : L2Space ℝ := (memLp_kernelIntegral hdk hc hC hdkb f).toLp (kernelIntegral dk f)
  have hDa : dL =ᵐ[volume] hillGreenD u v f0 := by
    have hh := MemLp.coeFn_toLp (memLp_kernelIntegral hdk hc hC hdkb f)
    have heq : kernelIntegral dk f=hillGreenD u v f0 :=
      (hkeq dk).trans (kernelIntegral_hillGreenDKernel huf hvf)
    exact hh.trans (Filter.Eventually.of_forall fun x => congrFun heq x)
  let hL : L2Space ℝ := potentialOp V (R f)-(E:ℂ) • R f+f
  have hha : hL =ᵐ[volume] fun x =>
      ((V x:ℂ)-(E:ℂ))*hillGreen u v f0 x+f0 x := by
    filter_upwards [Lp.coeFn_add (potentialOp V (R f)-(E:ℂ) • R f) f,
      Lp.coeFn_sub (potentialOp V (R f)) ((E:ℂ) • R f),
      Lp.coeFn_smul (E:ℂ) (R f),potentialOp_ae V (R f),hGa,hfae]
      with x hadd hsub hsmul hpot hGx hfx
    simp only [hL,hadd,Pi.add_apply,hsub,Pi.sub_apply,hsmul,Pi.smul_apply,
      hpot,hGx,hfx,smul_eq_mul]
    ring
  obtain ⟨hmem,hgraph⟩ := classical_L2_schrodinger_graph V
    (hillGreen_hasDerivAt hu hv hfc huf hvf)
    (hillGreenD_hasDerivAt hu hv hW hfc huf hvf)
    (R f) dL hL hGa hDa hha
  refine ⟨hmem,?_⟩
  rw [hgraph]
  dsimp only [hL]
  abel

#print axioms exists_hillGreen_resolvent

end Cantor.ThinSpectrum
