module

public import Cantor.InverseSpectral.DirectCauchy.ContinuousDirichletData
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-! # The genuine positive evaluation functional at planar infinity

Witnesses consist only of actual bounded continuous harmonic functions,
their literal carrier traces, and their actual limits at infinity. The
proved bounded Denjoy uniqueness theorem makes that limit well-defined.
Addition, scalar multiplication and constants prove linearity and unit
normalization. A genuinely nonnegative extension proves positivity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

structure BoundedDirichletInfinityWitness (K : Set ℝ) (f : C(K,ℝ)) where
  extension : ℂ→ℝ
  continuous : Continuous extension
  bounded : ∃M : ℝ,∀z,|extension z|≤M
  harmonic : HarmonicOnNhd extension (realCarrier K)ᶜ
  trace : ∀x : K,extension (x.val:ℂ)=f x
  value : ℝ
  limit : Tendsto extension (cobounded ℂ) (𝓝 value)

namespace BoundedDirichletInfinityWitness

variable {K : Set ℝ} {f g : C(K,ℝ)}

def add (W : BoundedDirichletInfinityWitness K f) (V : BoundedDirichletInfinityWitness K g) :
    BoundedDirichletInfinityWitness K (f+g) where
  extension z := W.extension z+V.extension z
  continuous := W.continuous.add V.continuous
  bounded := by
    obtain ⟨M,hM⟩ := W.bounded
    obtain ⟨N,hN⟩ := V.bounded
    exact ⟨M+N,fun z => (abs_add_le _ _).trans (add_le_add (hM z) (hN z))⟩
  harmonic := W.harmonic.add V.harmonic
  trace x := by simp only [W.trace x,V.trace x,ContinuousMap.add_apply]
  value := W.value+V.value
  limit := W.limit.add V.limit

def smul (c : ℝ) (W : BoundedDirichletInfinityWitness K f) :
    BoundedDirichletInfinityWitness K (c•f) where
  extension z := c*W.extension z
  continuous := continuous_const.mul W.continuous
  bounded := by
    obtain ⟨M,hM⟩ := W.bounded
    exact ⟨|c| * M,fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM z) (abs_nonneg c)⟩
  harmonic := by simpa only [Pi.smul_apply,smul_eq_mul] using! W.harmonic.const_smul (c:=c)
  trace x := by simp only [W.trace x,ContinuousMap.smul_apply,smul_eq_mul]
  value := c*W.value
  limit := tendsto_const_nhds.mul W.limit

def one : BoundedDirichletInfinityWitness K (1:C(K,ℝ)) where
  extension _ := 1
  continuous := continuous_const
  bounded := ⟨1,by simp⟩
  harmonic := harmonicOnNhd_const 1
  trace _ := by simp
  value := 1
  limit := tendsto_const_nhds

theorem value_unique (hK : IsClosed K) (hb : IsBounded K) (hm : 0<volume.real K)
    (W V : BoundedDirichletInfinityWitness K f) : W.value=V.value := by
  obtain ⟨M,hM⟩ := W.bounded
  obtain ⟨N,hN⟩ := V.bounded
  have heq : W.extension=V.extension := bounded_compact_denjoy_extension_unique hK hb hm
    W.continuous V.continuous W.harmonic V.harmonic hM hN (by
      intro z hz
      have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
      rw [hzr,W.trace ⟨z.re,hz.2⟩,V.trace ⟨z.re,hz.2⟩])
  exact tendsto_nhds_unique W.limit (heq ▸ V.limit)

theorem value_nonneg (W : BoundedDirichletInfinityWitness K f)
    (hW : ∀z,0≤W.extension z) : 0≤W.value :=
  ge_of_tendsto W.limit (Eventually.of_forall hW)

end BoundedDirichletInfinityWitness

variable {K : Set ℝ} (hK : IsClosed K) (hb : IsBounded K) (hm : 0<volume.real K)
  (hsolve : ∀f : C(K,ℝ),Nonempty (BoundedDirichletInfinityWitness K f))

def chosenDirichletInfinityWitness (f : C(K,ℝ)) : BoundedDirichletInfinityWitness K f :=
  Classical.choice (hsolve f)

def dirichletInfinityFunctional : C(K,ℝ)→ₗ[ℝ]ℝ where
  toFun f := (chosenDirichletInfinityWitness hsolve f).value
  map_add' f g := by
    exact BoundedDirichletInfinityWitness.value_unique hK hb hm
      (chosenDirichletInfinityWitness hsolve (f+g))
      ((chosenDirichletInfinityWitness hsolve f).add (chosenDirichletInfinityWitness hsolve g))
  map_smul' c f := by
    change (chosenDirichletInfinityWitness hsolve (c•f)).value=
      c*(chosenDirichletInfinityWitness hsolve f).value
    exact BoundedDirichletInfinityWitness.value_unique hK hb hm
      (chosenDirichletInfinityWitness hsolve (c•f))
      ((chosenDirichletInfinityWitness hsolve f).smul c)

theorem dirichletInfinityFunctional_one : dirichletInfinityFunctional hK hb hm hsolve 1=1 :=
  BoundedDirichletInfinityWitness.value_unique hK hb hm
    (chosenDirichletInfinityWitness hsolve 1) BoundedDirichletInfinityWitness.one

theorem dirichletInfinityFunctional_nonneg
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (f : C(K,ℝ)) (hf : 0≤f) : 0≤dirichletInfinityFunctional hK hb hm hsolve f := by
  obtain ⟨W,hW⟩ := hpositive f hf
  have heq := BoundedDirichletInfinityWitness.value_unique hK hb hm
    (chosenDirichletInfinityWitness hsolve f) W
  change 0≤(chosenDirichletInfinityWitness hsolve f).value
  rw [heq]
  exact W.value_nonneg hW

include hK hb hm hsolve in
theorem exists_harmonic_probability_measure_of_actual_dirichlet_solutions [CompactSpace K]
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z) :
    ∃mu : Measure K,IsProbabilityMeasure mu ∧ mu.Regular ∧
      ∀f : C(K,ℝ),∃W : BoundedDirichletInfinityWitness K f,
        ∫x,f x∂mu=W.value := by
  have hone := dirichletInfinityFunctional_one hK hb hm hsolve
  obtain ⟨mu,hmu,hreg,heval⟩ :=
    (dirichletInfinityFunctional hK hb hm hsolve).exists_isProbabilityMeasure_integral_eq_div
      (by rw [hone];norm_num)
      (dirichletInfinityFunctional_nonneg hK hb hm hsolve hpositive)
  refine ⟨mu,hmu,hreg,fun f => ⟨chosenDirichletInfinityWitness hsolve f,?_⟩⟩
  simpa only [hone,div_one] using! heval f

#print axioms BoundedDirichletInfinityWitness.add
#print axioms BoundedDirichletInfinityWitness.smul
#print axioms BoundedDirichletInfinityWitness.one
#print axioms BoundedDirichletInfinityWitness.value_unique
#print axioms BoundedDirichletInfinityWitness.value_nonneg
#print axioms dirichletInfinityFunctional
#print axioms dirichletInfinityFunctional_one
#print axioms dirichletInfinityFunctional_nonneg
#print axioms exists_harmonic_probability_measure_of_actual_dirichlet_solutions

end Cantor.InverseSpectral.DirectCauchy
