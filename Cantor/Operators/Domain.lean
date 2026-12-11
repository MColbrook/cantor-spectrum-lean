module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The actual continuum H² domain and distributional negative Laplacian

The ambient space is complex L² with Lebesgue measure on a finite-dimensional
real inner-product space. The domain is the usual Fourier/Bessel Sobolev H²
space as defined by Mathlib, not a predicate designed to encode a spectral
conclusion. The operator action is the unique L² representative of the
distributional negative Laplacian. No self-adjointness or spectral assertion is
assumed in these definitions.

Reuse: Moritz Doll's Mathlib distributional Sobolev space and Lp embedding,
Apache-2.0, pinned Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian Topology ENNReal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The complex Hilbert space L²(E) with Lebesgue measure. -/
abbrev L2Space := Lp ℂ 2 (volume : Measure E)

/-- The canonical continuous linear embedding into tempered distributions. -/
def toDistribution : L2Space E →L[ℂ] 𝓢'(E, ℂ) :=
  Lp.toTemperedDistributionCLM ℂ volume 2

theorem toDistribution_injective : Function.Injective (toDistribution E) := by
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ))

/-- The actual H²(E) domain inside complex L²(E). Mathlib's Fourier convention
uses a Bessel weight (1+|ξ|²), equivalent to the ordinary H² norm. -/
def h2Domain : Submodule ℂ (L2Space E) where
  carrier := {f | MemSobolev 2 2 (toDistribution E f)}
  zero_mem' := by
    change MemSobolev 2 2 (toDistribution E 0)
    rw [map_zero]
    exact memSobolev_fun_zero E ℂ 2 2
  add_mem' := by
    intro f g hf hg
    change MemSobolev 2 2 (toDistribution E (f + g))
    rw [map_add]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change MemSobolev 2 2 (toDistribution E (c • f))
    rw [map_smul]
    exact hf.smul c

@[simp] theorem mem_h2Domain (f : L2Space E) :
    f ∈ h2Domain E ↔ MemSobolev 2 2 (toDistribution E f) := Iff.rfl

/-- H² functions have an L² distributional negative Laplacian. -/
theorem exists_negativeLaplacian (f : h2Domain E) :
    ∃ g : L2Space E, toDistribution E g = -Δ (toDistribution E f.1) := by
  have h : MemSobolev 0 2 (-Δ (toDistribution E f.1)) := by
    simpa only [sub_self] using f.2.laplacian.neg
  obtain ⟨g, hg⟩ := memSobolev_zero_iff.mp h
  exact ⟨g, hg.symm⟩

/-- The L² realization of the distributional negative Laplacian on H². -/
def negativeLaplacian (f : h2Domain E) : L2Space E :=
  Classical.choose (exists_negativeLaplacian E f)

theorem negativeLaplacian_toDistribution (f : h2Domain E) :
    toDistribution E (negativeLaplacian E f) = -Δ (toDistribution E f.1) :=
  Classical.choose_spec (exists_negativeLaplacian E f)

/-- The differential action is independent of the L² representative choice. -/
theorem negativeLaplacian_unique (f : h2Domain E) (g : L2Space E)
    (hg : toDistribution E g = -Δ (toDistribution E f.1)) :
    negativeLaplacian E f = g :=
  toDistribution_injective E ((negativeLaplacian_toDistribution E f).trans hg.symm)

/-- The negative Laplacian is a complex-linear map on its genuine H² domain. -/
def negativeLaplacianLinearMap : h2Domain E →ₗ[ℂ] L2Space E where
  toFun := negativeLaplacian E
  map_add' f g := by
    apply toDistribution_injective E
    simp only [map_add, negativeLaplacian_toDistribution, Submodule.coe_add]
    rw [← TemperedDistribution.laplacianCLM_apply, map_add]
    simp [TemperedDistribution.laplacianCLM_apply, add_comm]
  map_smul' c f := by
    apply toDistribution_injective E
    simp only [map_smul, negativeLaplacian_toDistribution, Submodule.coe_smul]
    rw [← TemperedDistribution.laplacianCLM_apply, map_smul]
    simp [TemperedDistribution.laplacianCLM_apply]

/-- The continuum negative Laplacian as a genuinely partially defined operator
in L²(E), with domain exactly H²(E). -/
def freeLaplacian : L2Space E →ₗ.[ℂ] L2Space E where
  domain := h2Domain E
  toFun := negativeLaplacianLinearMap E

@[simp] theorem freeLaplacian_domain : (freeLaplacian E).domain = h2Domain E := rfl

theorem freeLaplacian_distribution_action (f : (freeLaplacian E).domain) :
    toDistribution E (freeLaplacian E f) = -Δ (toDistribution E f.1) :=
  negativeLaplacian_toDistribution E f

/-- Every Schwartz function lies in this H² domain. -/
theorem schwartz_mem_h2Domain (f : 𝓢(E, ℂ)) :
    f.toLp 2 (volume : Measure E) ∈ h2Domain E := by
  change MemSobolev 2 2 (Lp.toTemperedDistribution (f.toLp 2 (volume : Measure E)))
  rw [Lp.toTemperedDistribution_toLp_eq]
  exact f.memSobolev

/-- The operator domain H²(E) is dense in L²(E), via Schwartz functions. -/
theorem h2Domain_dense : Dense (h2Domain E : Set (L2Space E)) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  apply h.mono
  rintro f ⟨g, rfl⟩
  exact schwartz_mem_h2Domain E g

theorem freeLaplacian_dense : Dense ((freeLaplacian E).domain : Set (L2Space E)) :=
  h2Domain_dense E

/-- On genuine Schwartz functions the partial operator is the ordinary
classical negative Laplacian, viewed as an L² class. -/
theorem freeLaplacian_schwartz (f : 𝓢(E, ℂ)) :
    freeLaplacian E ⟨f.toLp 2 volume, schwartz_mem_h2Domain E f⟩ =
      -(Δ f).toLp 2 volume := by
  apply toDistribution_injective E
  rw [freeLaplacian_distribution_action, map_neg]
  simp only [toDistribution, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_toLp_eq,
    TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

end Cantor.Operators

#print axioms Cantor.Operators.toDistribution_injective
#print axioms Cantor.Operators.freeLaplacian_distribution_action
#print axioms Cantor.Operators.h2Domain_dense
#print axioms Cantor.Operators.freeLaplacian_schwartz
