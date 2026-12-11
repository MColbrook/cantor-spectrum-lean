module

public import Cantor.InverseSpectral.HomogeneousPW.LogMajorantBounds
public import Cantor.InverseSpectral.HomogeneousPW.BoundaryLogHarmonic
public import Cantor.InverseSpectral.HomogeneousPW.DenjoyBarriers
public import Cantor.InverseSpectral.HomogeneousPW.CriticalGapAllocation
public import Cantor.Operators.PerronGreenPositive

/-! # The genuine bounded-domain Green kernel is dominated by the explicit majorant

Canonical Perron competitors are compared with the actual harmonic
logarithmic potential by the maximum principle with eventual boundary
inequalities. Global nonnegativity of the majorant removes any need to
postulate continuity of the potential on the spectral boundary.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators
open scoped Topology ENNReal

theorem perronGreen_le_harmonic_majorant {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) {w : ℂ→ℝ} (hw : HarmonicOnNhd w Ω)
    (hmajor : ∀z∈Ω,z≠p → poleLog p z≤w z) {z : ℂ} (hz : z∈Ω) :
    perronGreen Ω p z≤w z-poleLog p z := by
  have hg := isBounded_poleLog_frontier hΩ hb hp
  have hbound : perronSolution Ω (poleLog p) z≤w z := by
    apply perronSolution_le_of_forall_le (perronFamily_nonempty hg.bddBelow)
    intro v hv
    rw [mem_perronFamily] at hv
    apply SubharmonicOn.le_of_forall_frontier_eventually_le hΩ hb hv.1 hw.neg.subharmonicOn ?_ z hz
    intro ξ hξ δ hδ
    have hξp : ξ≠p := by
      intro heq
      exact (hΩ.frontier_eq.subset hξ).2 (heq ▸ hp)
    have hvlim : Tendsto v (𝓝[Ω] ξ) (𝓝 (v ξ)) :=
      (hv.2.1 ξ (frontier_subset_closure hξ)).mono_left (nhdsWithin_mono ξ subset_closure)
    have hloglim : Tendsto (poleLog p) (𝓝[Ω] ξ) (𝓝 (poleLog p ξ)) :=
      (continuousAt_poleLog hξp).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠx in 𝓝[Ω] ξ,v x-poleLog p x<δ :=
      (tendsto_order.mp (hvlim.sub hloglim)).2 δ (by linarith [hv.2.2 ξ hξ])
    have hne : ∀ᶠx in 𝓝[Ω] ξ,x≠p :=
      mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hξp)
    filter_upwards [hev,hne,self_mem_nhdsWithin] with x hx hxp hxΩ
    linarith [hmajor x hxΩ hxp]
  exact sub_le_sub_right hbound _

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem boundaryLogPotential_harmonic_boundedDenjoy {A : Set ℝ} (hA : MeasurableSet A)
    (hb : IsBounded A) (hsub : A⊆D.finiteBands) (R : ℝ) :
    HarmonicOnNhd (boundaryLogPotential A) (D.boundedDenjoyDomain R) := by
  apply (boundaryLogPotential_harmonic hA hb).mono
  intro z hz hzin
  obtain ⟨x,hx,rfl⟩ := hzin
  exact hz.2 ⟨by simp,(by simpa only [ofReal_re] using D.isClosed_finiteBands.closure_subset_iff.mpr hsub hx)⟩

theorem perronGreen_critical_le_logGreenMajorant (j : Fin N) {A : Set ℝ}
    (hA : MeasurableSet A)
    (hsub : A⊆D.finiteBands∩Icc (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j))
    (hm : 0<volume.real A) {R : ℝ}
    (hp : (D.criticalRoot j:ℂ)∈D.boundedDenjoyDomain R) {z : ℂ}
    (hz : z∈D.boundedDenjoyDomain R) :
    perronGreen (D.boundedDenjoyDomain R) (D.criticalRoot j:ℂ) z≤
      logGreenMajorant A (D.criticalRoot j) (D.criticalRadius j) z := by
  have hI := hsub.trans inter_subset_right
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc
    (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j))).isBounded.subset hI
  let w : ℂ→ℝ := fun z=>1+Real.log (8*D.criticalRadius j/volume.real A)+boundaryLogPotential A z
  have hw : HarmonicOnNhd w (D.boundedDenjoyDomain R) :=
    (harmonicOnNhd_const _).add (D.boundaryLogPotential_harmonic_boundedDenjoy hA hb (hsub.trans inter_subset_left) R)
  have hmajor : ∀z∈D.boundedDenjoyDomain R,z≠(D.criticalRoot j:ℂ) →
      poleLog (D.criticalRoot j:ℂ) z≤w z := by
    intro z _ hzp
    have h := logGreenMajorant_nonneg hA (D.criticalRadius_pos j) hI hm hzp
    change 0≤w z-poleLog (D.criticalRoot j:ℂ) z at h
    linarith
  exact perronGreen_le_harmonic_majorant (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) hp hw hmajor hz

theorem perronGreen_critical_circle_le_density (j : Fin N) {A : Set ℝ}
    (hA : MeasurableSet A)
    (hsub : A⊆D.finiteBands∩Icc (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j))
    {kappa : ℝ} (hkappa : 0<kappa) (hmass : kappa*D.criticalRadius j/2≤volume.real A)
    {R : ℝ} (hp : (D.criticalRoot j:ℂ)∈D.boundedDenjoyDomain R) {z : ℂ}
    (hz : z∈D.boundedDenjoyDomain R) (hcircle : ‖z-(D.criticalRoot j:ℂ)‖=D.criticalRadius j/2) :
    perronGreen (D.boundedDenjoyDomain R) (D.criticalRoot j:ℂ) z≤1+Real.log (80/kappa) := by
  have hd := D.criticalRadius_pos j
  have hm : 0<volume.real A := (by positivity : 0<kappa*D.criticalRadius j/2).trans_le hmass
  exact (D.perronGreen_critical_le_logGreenMajorant j hA hsub hm hp hz).trans
    (logGreenMajorant_circle_le_density hA (D.criticalRadius_pos j) hkappa (hsub.trans inter_subset_right) hmass hcircle)

#print axioms Cantor.InverseSpectral.HomogeneousPW.perronGreen_le_harmonic_majorant
#print axioms boundaryLogPotential_harmonic_boundedDenjoy
#print axioms perronGreen_critical_le_logGreenMajorant
#print axioms perronGreen_critical_circle_le_density

end Cantor.InverseSpectral.Realization.FiniteGapData
