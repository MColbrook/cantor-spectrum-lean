module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureInfinity
public import Cantor.InverseSpectral.DirectCauchy.ContinuousHarmonicPoisson

/-! # Actual point evaluation and its harmonic probability measure

The same genuinely constructed bounded harmonic solutions used at
infinity also give positive unital evaluation at every planar point.
Actual uniqueness proves independence of the chosen extension. Compact
Riesz--Markov constructs the measure, and the proved Poisson formula
gives its genuine carrier lower bound for nonnegative data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem BoundedDirichletInfinityWitness.extension_unique {K : Set ℝ} {f : C(K,ℝ)}
    (hK : IsClosed K) (hb : IsBounded K) (hm : 0<volume.real K)
    (W V : BoundedDirichletInfinityWitness K f) : W.extension=V.extension := by
  obtain ⟨M,hM⟩ := W.bounded
  obtain ⟨N,hN⟩ := V.bounded
  apply bounded_compact_denjoy_extension_unique hK hb hm
    W.continuous V.continuous W.harmonic V.harmonic hM hN
  intro z hz
  have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [hzr,W.trace ⟨z.re,hz.2⟩,V.trace ⟨z.re,hz.2⟩]

variable {K : Set ℝ} (hK : IsClosed K) (hb : IsBounded K) (hm : 0<volume.real K)
  (hsolve : ∀f : C(K,ℝ),Nonempty (BoundedDirichletInfinityWitness K f))

def dirichletPointFunctional (p : ℂ) : C(K,ℝ)→ₗ[ℝ]ℝ where
  toFun f := (chosenDirichletInfinityWitness hsolve f).extension p
  map_add' f g := by
    exact congrArg (fun H : ℂ→ℝ => H p) (BoundedDirichletInfinityWitness.extension_unique hK hb hm
      (chosenDirichletInfinityWitness hsolve (f+g))
      ((chosenDirichletInfinityWitness hsolve f).add (chosenDirichletInfinityWitness hsolve g)))
  map_smul' c f := by
    change (chosenDirichletInfinityWitness hsolve (c•f)).extension p=
      c*(chosenDirichletInfinityWitness hsolve f).extension p
    exact congrArg (fun H : ℂ→ℝ => H p) (BoundedDirichletInfinityWitness.extension_unique hK hb hm
      (chosenDirichletInfinityWitness hsolve (c•f))
      ((chosenDirichletInfinityWitness hsolve f).smul c))

theorem dirichletPointFunctional_one (p : ℂ) : dirichletPointFunctional hK hb hm hsolve p 1=1 :=
  congrArg (fun H : ℂ→ℝ => H p) (BoundedDirichletInfinityWitness.extension_unique hK hb hm
    (chosenDirichletInfinityWitness hsolve 1) BoundedDirichletInfinityWitness.one)

theorem dirichletPointFunctional_nonneg
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (p : ℂ) (f : C(K,ℝ)) (hf : 0≤f) : 0≤dirichletPointFunctional hK hb hm hsolve p f := by
  obtain ⟨W,hW⟩ := hpositive f hf
  have heq := BoundedDirichletInfinityWitness.extension_unique hK hb hm
    (chosenDirichletInfinityWitness hsolve f) W
  change 0≤(chosenDirichletInfinityWitness hsolve f).extension p
  rw [heq]
  exact hW p

def IsHarmonicMeasureAtPoint (K : Set ℝ) (p : ℂ) (mu : Measure K) : Prop :=
  IsProbabilityMeasure mu ∧ mu.Regular ∧
    ∀f : C(K,ℝ),∀W : BoundedDirichletInfinityWitness K f,∫x,f x∂mu=W.extension p

include hK hb hm hsolve in
theorem exists_harmonic_probability_measure_at_point_of_actual_solutions [CompactSpace K]
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z) (p : ℂ) :
    ∃mu : Measure K,IsHarmonicMeasureAtPoint K p mu := by
  have hone := dirichletPointFunctional_one hK hb hm hsolve p
  obtain ⟨mu,hmu,hreg,heval⟩ :=
    (dirichletPointFunctional hK hb hm hsolve p).exists_isProbabilityMeasure_integral_eq_div
      (by rw [hone];norm_num)
      (dirichletPointFunctional_nonneg hK hb hm hsolve hpositive p)
  refine ⟨mu,hmu,hreg,?_⟩
  intro f W
  have heq := congrArg (fun H : ℂ→ℝ => H p) (BoundedDirichletInfinityWitness.extension_unique hK hb hm
    (chosenDirichletInfinityWitness hsolve f) W)
  have hval : (∫x,f x∂mu)=(chosenDirichletInfinityWitness hsolve f).extension p := by
    simpa only [hone,div_one] using! heval f
  exact hval.trans heq

theorem point_harmonic_measure_carrier_poisson_lower {K : Set ℝ} {p : ℂ} {mu : Measure K}
    (hmu : IsHarmonicMeasureAtPoint K p mu) {f : C(K,ℝ)}
    (W : BoundedDirichletInfinityWitness K f) (hW0 : ∀z,0≤W.extension z) (hp : 0<p.im) :
    (∫t in K,TauCeti.upperHalfPlanePoissonKernel p t*W.extension (t:ℂ))≤∫x,f x∂mu := by
  obtain ⟨M,hM⟩ := W.bounded
  rw [hmu.2.2 f W]
  apply carrier_poisson_integral_le_actual_harmonic W.continuous
    (W.harmonic.mono (by intro z hz hzin;exact (show 0<z.im from hz).ne' hzin.1)) hW0
    (fun z => (le_abs_self _).trans (hM z)) K hp

#print axioms BoundedDirichletInfinityWitness.extension_unique
#print axioms dirichletPointFunctional
#print axioms dirichletPointFunctional_one
#print axioms dirichletPointFunctional_nonneg
#print axioms exists_harmonic_probability_measure_at_point_of_actual_solutions
#print axioms point_harmonic_measure_carrier_poisson_lower

end Cantor.InverseSpectral.DirectCauchy
