module

public import Cantor.InverseSpectral.HomogeneousPW.GlobalDenjoyBarrier

/-! # Actual boundary limits of the exhausted harmonic allocations

For a bounded allocation, a genuine global barrier has a positive
minimum on its compact closure away from the boundary point. Comparison
with this barrier is uniform in the exhaustion radius. Consequently the
actual harmonic limit tends to zero at every carrier point outside the
closure of the allocation, including finite band endpoints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology

theorem perron_indicator_le_continuous_superharmonic {Ω A : Set ℂ}
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) {W : ℂ→ℝ} (hWc : Continuous W)
    (hWs : SubharmonicOn (-W) Ω)
    (hbound : ∀z∈frontier Ω,A.indicator (fun _=>(1:ℝ)) z≤W z)
    {z : ℂ} (hz : z∈closure Ω) :
    perronSolution Ω (A.indicator (fun _=>1)) z≤W z := by
  apply perronSolution_le_of_forall_le ⟨_,zero_mem_indicator_perronFamily _ _⟩
  intro v hv
  rw [mem_perronFamily] at hv
  exact SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg hΩ hb hv.1 hv.2.1
    hWs hWc.continuousOn (fun x hx=>(hv.2.2 x hx).trans (hbound x hx)) z hz

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exhaustedDenjoyPerron_tendsto_zero {A : Set ℝ} (hb : IsBounded A)
    {ξ : ℂ} (hξ : ξ∈D.complexFiniteBands) (hξA : ξ.re∉closure A) (R : ℝ) :
    Tendsto (D.exhaustedDenjoyPerron R A) (𝓝 ξ) (𝓝 0) := by
  classical
  obtain ⟨W,hWc,hWbar,hWbounds,hWpos⟩:=D.exists_global_denjoy_barrier hξ
  let K : Set ℂ:=Complex.ofReal '' closure A
  have hK : IsCompact K:=hb.isCompact_closure.image Complex.continuous_ofReal
  have hξK : ξ∉K := by
    rintro ⟨x,hx,hxeq⟩
    apply hξA
    have hre:=congrArg Complex.re hxeq
    simpa only [Complex.ofReal_re] using hre ▸ hx
  obtain ⟨m,hm,hmW⟩:=hK.exists_forall_le' hWc.continuousOn
    (fun z hz=>hWpos z (fun heq=>hξK (heq ▸ hz)))
  have hsup (S : ℝ) (z : ℂ) (hz : z∈closure (D.boundedDenjoyDomain S)) :
      D.boundedDenjoyPerron S A z≤W z/m := by
    have hneg : SubharmonicOn (-(fun z=>W z/m)) (D.boundedDenjoyDomain S) := by
      have hinc : D.boundedDenjoyDomain S⊆D.complexFiniteBandsᶜ:=fun z hz=>hz.2
      have hh:=(hWbar.subharmonicOn_neg.mono hinc).const_smul
        (show 0≤1/m by positivity)
      convert hh using 1
      ext z
      simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      ring
    apply perron_indicator_le_continuous_superharmonic (D.isOpen_boundedDenjoyDomain S)
      (D.isBounded_boundedDenjoyDomain S) (hWc.div_const m) hneg ?_ hz
    intro x _
    by_cases hx : x∈realBoundarySet A
    · rw [Set.indicator_of_mem hx]
      apply (le_div_iff₀ hm).mpr
      rw [one_mul]
      apply hmW
      refine ⟨x.re,subset_closure hx.2,?_⟩
      simpa only [hx.1,ofReal_zero,zero_mul,add_zero] using Complex.re_add_im x
    · rw [Set.indicator_of_notMem hx]
      exact div_nonneg (hWbounds x).1 hm.le
  have hupp (z : ℂ) : D.exhaustedDenjoyPerron R A z≤W z/m := by
    apply ciSup_le
    intro n
    by_cases hz : z∈D.boundedDenjoyDomain (R+n)
    · simpa only [clippedDenjoyPerron,if_pos hz] using hsup (R+n) z (subset_closure hz)
    · simpa only [clippedDenjoyPerron,if_neg hz] using div_nonneg (hWbounds z).1 hm.le
  have hlim : Tendsto (fun z=>W z/m) (𝓝 ξ) (𝓝 0) := by
    simpa only [hWbar.apply_self,zero_div] using (hWc.tendsto ξ).div_const m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (D.exhaustedDenjoyPerron_nonneg R A))
    (Filter.Eventually.of_forall hupp)

#print axioms exhaustedDenjoyPerron_tendsto_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
