module

public import Cantor.Operators.GreenPoleRegularization
public import Cantor.Operators.ClassicalDirichletReciprocity

/-! # Genuine L² forcing of the actual regularized Green function -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian

theorem memLp_laplacian_regularizedGreen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) (B : ContDiffBump p) (hB : tsupport (B : ℂ→ℝ)⊆Ω) :
    MemLp (Δ (regularizedGreen Ω p B)) 2 (volume.restrict Ω) := by
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hcont : ContinuousOn (Δ (regularizedGreen Ω p B)) Ω :=
    ((contDiffOn_regularizedGreen hΩ hb hp B).of_le (by simp)).continuousOn_laplacian hΩ
  have hbounded : BddAbove ((fun z=>‖Δ (regularizedGreen Ω p B) z‖) '' tsupport (B : ℂ→ℝ)) :=
    ((B.hasCompactSupport.isCompact.image_of_continuousOn (hcont.norm.mono hB)).isBounded).bddAbove
  obtain ⟨M,hM⟩ := hbounded
  apply MemLp.of_bound (hcont.aestronglyMeasurable hΩ.measurableSet) (max M 0)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  by_cases hzB : z∈tsupport (B : ℂ→ℝ)
  · exact (hM ⟨z,hzB,rfl⟩).trans (le_max_left _ _)
  · rw [laplacian_regularizedGreen_eq_zero_of_notMem_tsupport hΩ hb hp hz B hzB,norm_zero]
    exact le_max_right _ _

theorem regularizedGreen_dirichlet_reciprocity {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {p q : ℂ} (hp : p∈Ω) (hq : q∈Ω)
    (B : ContDiffBump p) (hB : tsupport (B : ℂ→ℝ)⊆Ω)
    (C : ContDiffBump q) (hC : tsupport (C : ℂ→ℝ)⊆Ω) :
    (∫z in Ω,regularizedGreen Ω p B z*Δ (regularizedGreen Ω q C) z)=
      (∫z in Ω,regularizedGreen Ω q C z*Δ (regularizedGreen Ω p B) z) :=
  setIntegral_mul_laplacian_comm_of_classical_zero_boundary hb
    (contDiffOn_regularizedGreen Ω.isOpen hb hp B)
    (continuousOn_regularizedGreen Ω.isOpen hb hreg hp B)
    (regularizedGreen_eq_zero_frontier Ω.isOpen hb hreg hp B hB)
    (contDiffOn_regularizedGreen Ω.isOpen hb hq C)
    (continuousOn_regularizedGreen Ω.isOpen hb hreg hq C)
    (regularizedGreen_eq_zero_frontier Ω.isOpen hb hreg hq C hC)
    (memLp_laplacian_regularizedGreen Ω.isOpen hb hp B hB)
    (memLp_laplacian_regularizedGreen Ω.isOpen hb hq C hC)

#print axioms memLp_laplacian_regularizedGreen
#print axioms regularizedGreen_dirichlet_reciprocity

end Cantor.Operators
