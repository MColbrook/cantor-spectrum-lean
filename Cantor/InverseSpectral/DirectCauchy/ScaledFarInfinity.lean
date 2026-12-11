module

public import Cantor.InverseSpectral.DirectCauchy.SimilarityAtInfinity
public import Cantor.InverseSpectral.DirectCauchy.FarExteriorComparison

/-! # The actual supported-boundary infinity ratio at every centre and scale

Actual bounded continuous harmonic tests are pulled back by the literal
proper similarity. Their source interval, signs, reflection and limits
are proved to transform correctly. The far-infinity ratio therefore
keeps one universal constant at every original centre and scale.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate BoundedContinuousFunction

def denjoyTestPullback (c R : ℝ) (u : ℂ →ᵇ ℝ) : ℂ →ᵇ ℝ :=
  u.compContinuous ⟨denjoySimilarity c R,continuous_denjoySimilarity c R⟩

theorem denjoyTestPullback_apply (c R : ℝ) (u : ℂ →ᵇ ℝ) (z : ℂ) :
    denjoyTestPullback c R u z=u (denjoySimilarity c R z) := rfl

structure IsScaledDenjoyBoundaryTest (K : Set ℝ) (c R : ℝ) (u : ℂ →ᵇ ℝ) : Prop where
  harmonic : HarmonicOnNhd u (realCarrier K)ᶜ
  nonnegative : ∀z, 0 ≤ u z
  symmetric : ∀z, u (conj z)=u z
  zero_away : ∀z ∈ realCarrier K, R/2 ≤ |z.re-c| → u z=0

theorem IsScaledDenjoyBoundaryTest.pullback {K : Set ℝ} {c R : ℝ} (hR : 0 < R)
    {u : ℂ →ᵇ ℝ} (hu : IsScaledDenjoyBoundaryTest K c R u) :
    IsDenjoyBoundaryTest (denjoyScaledCarrier K c R) (denjoyTestPullback c R u) := by
  refine ⟨?_,fun z => hu.nonnegative _,?_,?_⟩
  · intro z hz
    exact (harmonicAt_comp_const_add_smul_iff (c : ℂ) hR.ne').mpr
      (hu.harmonic _ (fun h => hz ((denjoySimilarity_mem_carrier_iff c hR z).mp h)))
  · intro z
    simp only [denjoyTestPullback_apply,denjoySimilarity_conj,hu.symmetric]
  · intro z hz hfar
    apply hu.zero_away _ ((denjoySimilarity_mem_carrier_iff c hR z).mpr hz)
    have heq : |(denjoySimilarity c R z).re-c|=R*|z.re| := by
      simp only [denjoySimilarity,Complex.add_re,Complex.ofReal_re,Complex.smul_re,
        smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos hR]
    rw [heq]
    calc
      R/2=R*(1/2) := by ring
      _ ≤ R*|z.re| := mul_le_mul_of_nonneg_left hfar hR.le

theorem exists_uniform_scaled_far_infinity_ratio :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀c R : ℝ, 0 < R → ∀u v : ℂ →ᵇ ℝ,
        IsScaledDenjoyBoundaryTest K c R u → IsScaledDenjoyBoundaryTest K c R v →
        ∀a b : ℝ, Tendsto u (cobounded ℂ) (𝓝 a) → Tendsto v (cobounded ℂ) (𝓝 b) →
          a*v (denjoySimilarity c R I) ≤ C*u (denjoySimilarity c R I)*b := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_far_infinity_ratio
  refine ⟨C,hC,?_⟩
  intro K hK g hgc hgh hgp hgz c R hR u v hu hv a b ha hb
  have hg := denjoySimilarity_positive_potential hgc hgh hgp hgz c hR
  have hproper := tendsto_denjoySimilarity_cobounded c hR
  have hU : Tendsto (denjoyTestPullback c R u) (cobounded ℂ) (𝓝 a) := ha.comp hproper
  have hV : Tendsto (denjoyTestPullback c R v) (cobounded ℂ) (𝓝 b) := hb.comp hproper
  have h := hbound (denjoyScaledCarrier K c R) (isClosed_denjoyScaledCarrier hK c R)
    (g ∘ denjoySimilarity c R) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    (denjoyTestPullback c R u) (denjoyTestPullback c R v) (hu.pullback hR) (hv.pullback hR) a b hU hV
  simpa only [denjoyTestPullback_apply] using h

#print axioms denjoyTestPullback_apply
#print axioms IsScaledDenjoyBoundaryTest.pullback
#print axioms exists_uniform_scaled_far_infinity_ratio

end Cantor.InverseSpectral.DirectCauchy
