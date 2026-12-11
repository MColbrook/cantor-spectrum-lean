module

public import Cantor.InverseSpectral.Realization.CompactKernelCoefficients
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Actual Green coefficients are uniformly bounded along uniform potential limits

The canonical Dyson construction is jointly continuous in the actual BCF
potential, energy and time. Compact-forcing integrals preserve this continuity.
A convergent sequence together with its limit is genuinely compact; multiplying
by a closed energy ball gives all required uniform coefficient bounds.
Thus neither a uniform coefficient hypothesis nor a supplied flow bound is
needed in the eventual application of the uniform Green-moment theorem.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.ComplexFundamental
open scoped BoundedContinuousFunction Topology

theorem continuous_complexCoefficient_with_potential :
    Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ => coefficient p.1.1 p.1.2 p.2) := by
  have heval : Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ => p.1.1 p.2) :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  change Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ =>
    freeCoefficient+((p.1.1 p.2:ℂ)-p.1.2) • positionCoefficient)
  exact continuous_const.add (((Complex.continuous_ofReal.comp heval).sub
    continuous_fst.snd).smul continuous_const)

theorem continuous_complexFlow_with_potential :
    Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ => flow p.1.1 p.1.2 p.2) := by
  simpa only [flow] using continuous_parametric_dysonSeriesLeft
    (p := fun q : (ℝ →ᵇ ℝ) × ℂ => coefficient q.1 q.2)
    continuous_complexCoefficient_with_potential

theorem continuous_complexCosine_with_potential :
    Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ => cosine p.1.1 p.1.2 p.2) :=
  (continuous_complexFlow_with_potential.clm_apply continuous_const).fst

theorem continuous_complexSine_with_potential :
    Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × ℝ => sine p.1.1 p.1.2 p.2) :=
  (continuous_complexFlow_with_potential.clm_apply continuous_const).fst

theorem continuous_compact_parameter_integral
    {P : Type*} [TopologicalSpace P] {g : P → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun p : P => ∫ x : ℝ, g p x*f x) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport f) hfs
  · exact (hg.mul (hf.comp continuous_snd)).continuousOn
  · intro p x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

theorem continuous_cosineCoefficient_with_potential {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun p : (ℝ →ᵇ ℝ) × ℂ => cosineCoefficient p.1 f p.2) := by
  have hbar : HasCompactSupport (fun x => star (f x)) := hfs.comp_left (by simp : star (0:ℂ)=0)
  exact (continuous_compact_parameter_integral continuous_complexCosine_with_potential hf.star hbar).mul
    (continuous_compact_parameter_integral continuous_complexCosine_with_potential hf hfs)

theorem continuous_sineCoefficient_with_potential {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun p : (ℝ →ᵇ ℝ) × ℂ => sineCoefficient p.1 f p.2) := by
  have hbar : HasCompactSupport (fun x => star (f x)) := hfs.comp_left (by simp : star (0:ℂ)=0)
  exact ((continuous_compact_parameter_integral continuous_complexSine_with_potential hf.star hbar).mul
    (continuous_compact_parameter_integral continuous_complexSine_with_potential hf hfs)).div_const 2

theorem continuous_complexCrossTerm_with_potential :
    Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × (ℝ × ℝ) => crossTerm p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hmin : Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × (ℝ × ℝ) => (p.1,min p.2.1 p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.min continuous_snd.snd)
  have hmax : Continuous (fun p : ((ℝ →ᵇ ℝ) × ℂ) × (ℝ × ℝ) => (p.1,max p.2.1 p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.max continuous_snd.snd)
  exact (((continuous_complexSine_with_potential.comp hmin).mul
    (continuous_complexCosine_with_potential.comp hmax)).sub
    ((continuous_complexCosine_with_potential.comp hmin).mul
    (continuous_complexSine_with_potential.comp hmax))).div_const 2

theorem continuous_crossCoefficient_with_potential {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun p : (ℝ →ᵇ ℝ) × ℂ => crossCoefficient p.1 f p.2) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport f  ×ˢ  tsupport f) (hfs.prod hfs)
  · exact ((continuous_complexCrossTerm_with_potential.mul
      (hf.star.comp continuous_snd.fst)).mul (hf.comp continuous_snd.snd)).continuousOn
  · intro p q _ hq
    by_cases hleft : q.1∈tsupport f
    · have hright : q.2∉tsupport f := fun hright => hq ⟨hleft,hright⟩
      simp [image_eq_zero_of_notMem_tsupport hright]
    · simp [image_eq_zero_of_notMem_tsupport hleft]

theorem exists_uniform_energy_bound_of_tendsto
    {P : Type*} [TopologicalSpace P] {p : P} {pseq : ℕ → P}
    (hlim : Tendsto pseq atTop (𝓝 p)) {a : P × ℂ → ℂ} (ha : Continuous a) (R : ℝ) :
    ∃ M : ℝ, 0≤M ∧ ∀ N z, ‖z‖≤R → ‖a (pseq N,z)‖≤M := by
  have hK : IsCompact ((insert p (range pseq)) ×ˢ closedBall (0:ℂ) R) :=
    hlim.isCompact_insert_range.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro N z hz
  exact (hM (pseq N,z) ⟨Or.inr (mem_range_self N),by
    simpa only [mem_closedBall,dist_zero_right] using hz⟩).trans (le_max_left _ _)

def compactGreenCoefficient (f : ℝ → ℂ) (i : Fin 3) (V : ℝ →ᵇ ℝ) (z : ℂ) : ℂ :=
  if i=0 then cosineCoefficient V f z else if i=1 then sineCoefficient V f z else crossCoefficient V f z

theorem continuous_compactGreenCoefficient_with_potential {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) (i : Fin 3) :
    Continuous (fun p : (ℝ →ᵇ ℝ) × ℂ => compactGreenCoefficient f i p.1 p.2) := by
  by_cases hi0 : i=0
  · simpa [compactGreenCoefficient,hi0] using
      continuous_cosineCoefficient_with_potential hf hfs
  · by_cases hi1 : i=1
    · simpa [compactGreenCoefficient,hi0,hi1] using
        continuous_sineCoefficient_with_potential hf hfs
    · simpa [compactGreenCoefficient,hi0,hi1] using
        continuous_crossCoefficient_with_potential hf hfs

theorem exists_uniform_compactGreenCoefficient_bound
    {V : ℝ →ᵇ ℝ} {W : ℕ → ℝ →ᵇ ℝ} (hlim : Tendsto W atTop (𝓝 V))
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) (R : ℝ) :
    ∃ M : Fin 3 → ℝ, (∀ i, 0≤M i) ∧
      ∀ N i z, ‖z‖≤R → ‖compactGreenCoefficient f i (W N) z‖≤M i := by
  choose M hM hMb using fun i : Fin 3 => exists_uniform_energy_bound_of_tendsto hlim
    (continuous_compactGreenCoefficient_with_potential hf hfs i) R
  exact ⟨M,hM,fun N i z hz => hMb i N z hz⟩

end Cantor.Operators

#print axioms Cantor.Operators.continuous_complexCoefficient_with_potential
#print axioms Cantor.Operators.continuous_complexFlow_with_potential
#print axioms Cantor.Operators.continuous_complexCosine_with_potential
#print axioms Cantor.Operators.continuous_complexSine_with_potential
#print axioms Cantor.Operators.continuous_compact_parameter_integral
#print axioms Cantor.Operators.continuous_cosineCoefficient_with_potential
#print axioms Cantor.Operators.continuous_sineCoefficient_with_potential
#print axioms Cantor.Operators.continuous_complexCrossTerm_with_potential
#print axioms Cantor.Operators.continuous_crossCoefficient_with_potential
#print axioms Cantor.Operators.exists_uniform_energy_bound_of_tendsto
#print axioms Cantor.Operators.continuous_compactGreenCoefficient_with_potential
#print axioms Cantor.Operators.exists_uniform_compactGreenCoefficient_bound
