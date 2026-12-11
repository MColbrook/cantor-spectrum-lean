module

public import Cantor.InverseSpectral.HomogeneousPW.GreenMajorantComparison
public import Cantor.InverseSpectral.HomogeneousPW.ActualPerronAllocation

/-! # Actual Green-to-Perron comparison outside a critical-point circle

Both functions are genuine constructed harmonic functions. The maximum
principle uses the proved inner-circle estimate and actual Green boundary
limits from barriers; nonnegative Perron values control the outer boundary.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators
open scoped Topology ENNReal

theorem perronGreen_le_mul_of_circle {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hreg : ∀ξ∈frontier Ω,∃w,IsBarrier Ω ξ w) {p : ℂ} {r : ℝ} (hr : 0<r)
    (hball : closedBall p r⊆Ω) {ω : ℂ→ℝ} (hω : HarmonicOnNhd ω Ω)
    (hωn : ∀z∈Ω,0≤ω z) {C : ℝ} (hC : 0≤C)
    (hcircle : ∀z∈sphere p r,perronGreen Ω p z≤C*ω z)
    {z : ℂ} (hz : z∈Ω) (hzr : r<dist z p) : perronGreen Ω p z≤C*ω z := by
  let U : Set ℂ := Ω∩(closedBall p r)ᶜ
  have hU : IsOpen U := hΩ.inter isClosed_closedBall.isOpen_compl
  have hUb : IsBounded U := hb.subset inter_subset_left
  have hp : p∈Ω := hball (mem_closedBall_self hr.le)
  have hG : HarmonicOnNhd (perronGreen Ω p) U := by
    apply (harmonicOnNhd_perronGreen hΩ hb hp).mono
    intro x hx
    refine ⟨hx.1,?_⟩
    intro heq
    exact hx.2 (heq ▸ mem_closedBall_self hr.le)
  have hφ : HarmonicOnNhd (fun x=>C*ω x) Ω := by
    have heq : (fun x=>C*ω x)=C • ω := rfl
    rw [heq]
    exact hω.const_smul
  have hcompare := SubharmonicOn.le_of_forall_frontier_eventually_le hU hUb hG.subharmonicOn
    (hφ.mono inter_subset_left).neg.subharmonicOn
  apply hcompare ?_ z ⟨hz,not_le.mpr hzr⟩
  intro ξ hξ δ hδ
  rcases frontier_inter_subset Ω (closedBall p r)ᶜ hξ with houter|hinner
  · obtain ⟨w,hw⟩ := hreg ξ houter.1
    have hUcl : U⊆closure Ω := fun x hx=>subset_closure hx.1
    have hlim := (tendsto_perronGreen_of_isBarrier hΩ hb hp houter.1 hw).mono_left
      (nhdsWithin_mono ξ hUcl)
    have hev : ∀ᶠx in 𝓝[U] ξ,perronGreen Ω p x<δ := (tendsto_order.mp hlim).2 δ hδ
    filter_upwards [hev,self_mem_nhdsWithin] with x hx hxU
    have hnon := mul_nonneg hC (hωn x hxU.1)
    linarith
  · have hs : ξ∈sphere p r := by
      have hfr := hinner.2
      rw [frontier_compl,frontier_closedBall _ hr.ne'] at hfr
      exact hfr
    have hξΩ : ξ∈Ω := hball (sphere_subset_closedBall hs)
    have hξp : ξ≠p := by
      intro heq
      have hdist := mem_sphere.mp hs
      rw [heq,dist_self] at hdist
      linarith
    have hGc := (harmonicOnNhd_perronGreen hΩ hb hp ξ ⟨hξΩ,hξp⟩).1.continuousAt
    have hφc := (hφ ξ hξΩ).1.continuousAt
    have hlim : Tendsto (fun x=>perronGreen Ω p x-C*ω x) (𝓝[U] ξ)
        (𝓝 (perronGreen Ω p ξ-C*ω ξ)) :=
      (hGc.tendsto.sub hφc.tendsto).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠx in 𝓝[U] ξ,perronGreen Ω p x-C*ω x<δ :=
      (tendsto_order.mp hlim).2 δ (by linarith [hcircle ξ hs])
    exact hev.mono fun x hx=>by linarith

#print axioms perronGreen_le_mul_of_circle

end Cantor.InverseSpectral.HomogeneousPW
