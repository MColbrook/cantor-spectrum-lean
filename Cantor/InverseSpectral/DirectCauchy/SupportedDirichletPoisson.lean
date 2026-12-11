module

public import Cantor.InverseSpectral.DirectCauchy.DirichletWitnessBcf
public import Cantor.InverseSpectral.DirectCauchy.ScaledFarInfinity
public import Cantor.InverseSpectral.DirectCauchy.ContinuousHarmonicPoisson
public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower

/-! # The actual Poisson lower bound for supported Dirichlet data

The extension is an actual bounded continuous harmonic solution with its
literal carrier trace. The Poisson comparison is proved, and the explicit
kernel bound gives the constant 1/(10*pi*r). No density of harmonic
measure or boundary Harnack assumption is introduced here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ComplexConjugate BoundedContinuousFunction

def restrictCarrierDatum (K : Set ℝ) (f : C(ℝ,ℝ)) : C(K,ℝ) :=
  f.comp ⟨Subtype.val,continuous_subtype_val⟩

theorem BoundedDirichletInfinityWitness.harmonic_upper {K : Set ℝ} {f : C(K,ℝ)}
    (W : BoundedDirichletInfinityWitness K f) : HarmonicOnNhd W.extension upperHalfPlaneSet := by
  intro z hz
  apply W.harmonic z
  intro h
  have : z.im=0 := h.1
  exact (ne_of_gt hz) this

theorem supported_dirichlet_poisson_lower {K : Set ℝ} (hK : IsCompact K)
    {c r : ℝ} (hr : 0 < r) (f : C(ℝ,ℝ)) (hf : ∀t,0 ≤ f t)
    (hfs : ∀t,r ≤ |t-c| → f t=0)
    (W : BoundedDirichletInfinityWitness K (restrictCarrierDatum K f))
    (hW : ∀z,0 ≤ W.extension z) :
    (1/(10*Real.pi*r))*(∫t in K,f t) ≤ W.extension ((c:ℂ)+((2*r:ℝ):ℂ)*I) := by
  let p : ℂ := (c:ℂ)+((2*r:ℝ):ℂ)*I
  have hp : 0 < p.im := by dsimp only [p]; simp; positivity
  obtain ⟨M,hM⟩ := W.bounded
  have hWM (z : ℂ) : W.extension z ≤ M := (le_abs_self _).trans (hM z)
  have hcomp := carrier_poisson_integral_le_actual_harmonic W.continuous W.harmonic_upper hW hWM K hp
  have hfi : IntegrableOn f K := f.continuous.continuousOn.integrableOn_compact hK
  have hki : Integrable (upperHalfPlanePoissonKernel p) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel p
  have hprod : Integrable (fun t : ℝ => upperHalfPlanePoissonKernel p t*W.extension (t:ℂ)) :=
    hki.mul_bdd (W.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hM (t:ℂ)))
  have hpoint (t : ℝ) (ht : t∈K) :
      (1/(10*Real.pi*r))*f t ≤ upperHalfPlanePoissonKernel p t*W.extension (t:ℂ) := by
    have htrace : W.extension (t:ℂ)=f t := W.trace ⟨t,ht⟩
    rw [htrace]
    by_cases hfar : r ≤ |t-c|
    · rw [hfs t hfar,mul_zero,mul_zero]
    · have hsmall : |t-c| < r := lt_of_not_ge hfar
      have hint : t∈Icc (c-2*(2*r)) (c+2*(2*r)) := by
        have hab := abs_lt.mp hsmall
        constructor <;> linarith
      have hl := poisson_kernel_lower_on_local_interval (by positivity : 0 < 2*r) hint
      have heq : 5*Real.pi*(2*r)=10*Real.pi*r := by ring
      rw [heq] at hl
      exact mul_le_mul_of_nonneg_right hl (hf t)
  have hmono := integral_mono_ae (hfi.const_mul (1/(10*Real.pi*r))) hprod.restrict
    (ae_restrict_of_forall_mem hK.measurableSet hpoint)
  rw [integral_const_mul] at hmono
  exact hmono.trans hcomp

theorem supported_dirichlet_is_scaled_test {K : Set ℝ} (hK : IsClosed K)
    (hb : IsBounded K) (hm : 0 < volume.real K) {c r : ℝ}
    (f : C(ℝ,ℝ)) (hfs : ∀t,r ≤ |t-c| → f t=0)
    (W : BoundedDirichletInfinityWitness K (restrictCarrierDatum K f))
    (hW : ∀z,0 ≤ W.extension z) :
    IsScaledDenjoyBoundaryTest K c (2*r) W.toBCF := by
  refine ⟨W.harmonic,hW,W.reflection_symmetric hK hb hm,?_⟩
  intro z hz hfar
  have hzreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz.1]
  change W.extension z=0
  rw [hzreal,W.trace ⟨z.re,hz.2⟩]
  change f z.re=0
  apply hfs
  linarith

#print axioms BoundedDirichletInfinityWitness.harmonic_upper
#print axioms supported_dirichlet_poisson_lower
#print axioms supported_dirichlet_is_scaled_test

end Cantor.InverseSpectral.DirectCauchy
