module

public import Cantor.Operators.PerronGreenSymmetry

/-! # Actual harmonicity, boundary limit and pole limit in the pole variable

These are consequences of the proved Green symmetry. In particular the
Perron construction is not assumed harmonic in its boundary-data parameter.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology

theorem eventuallyEq_perronGreen_swap {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {q z : ℂ} (hq : q∈Ω) (hz : z∈Ω) :
    (fun p=>perronGreen Ω p q)=ᶠ[𝓝 z] perronGreen Ω q := by
  filter_upwards [Ω.isOpen.mem_nhds hz] with p hp
  exact perronGreen_symm hb hreg hp hq

theorem harmonicOnNhd_perronGreen_pole {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {q : ℂ} (hq : q∈Ω) :
    HarmonicOnNhd (fun p=>perronGreen Ω p q) ((Ω : Set ℂ)\{q}) := by
  intro z hz
  exact (harmonicAt_congr_nhds (eventuallyEq_perronGreen_swap hb hreg hq hz.1)).mpr
    (harmonicOnNhd_perronGreen Ω.isOpen hb hq z hz)

theorem tendsto_perronGreen_pole_of_isBarrier {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {q ξ : ℂ} (hq : q∈Ω) (hξ : ξ∈frontier (Ω : Set ℂ)) :
    Tendsto (fun p=>perronGreen Ω p q) (𝓝[(Ω : Set ℂ)] ξ) (𝓝 0) := by
  obtain ⟨w,hw⟩ := hreg ξ hξ
  have hlim := tendsto_perronGreen_of_isBarrier Ω.isOpen hb hq hξ hw
  apply (hlim.mono_left (nhdsWithin_mono _ subset_closure)).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (perronGreen_symm hb hreg hp hq).symm

theorem tendsto_perronGreen_pole_atTop {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {q : ℂ} (hq : q∈Ω) :
    Tendsto (fun p=>perronGreen Ω p q) (𝓝[≠] q) atTop := by
  apply (tendsto_perronGreen_atTop Ω.isOpen hb hq).congr'
  exact (eventuallyEq_perronGreen_swap hb hreg hq hq).symm.filter_mono nhdsWithin_le_nhds

#print axioms eventuallyEq_perronGreen_swap
#print axioms harmonicOnNhd_perronGreen_pole
#print axioms tendsto_perronGreen_pole_of_isBarrier
#print axioms tendsto_perronGreen_pole_atTop

end Cantor.Operators
