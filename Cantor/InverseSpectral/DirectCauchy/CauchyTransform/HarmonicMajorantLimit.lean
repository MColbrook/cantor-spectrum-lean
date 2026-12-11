module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicCompactness

/-! # Constructing global harmonic majorants by actual harmonic compactness

This extends the earlier InfiniteAbel harmonic compactness proof from one
global bound to literal bounds on each compact subset. The common local
interior Lipschitz estimate, canonical Arzela-Ascoli, and canonical harmonic
limit theorem construct the harmonic limit. No subsequence or harmonic
limit is a supplied premise. The final inequality needs only pointwise
convergence of the quantities to be majorized.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter InnerProductSpace Metric Set TauCeti
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem equicontinuousOn_of_locally_bounded_harmonic
    {U : ℕ → ℂ → ℝ} {Omega : Set ℂ} (hO : IsOpen Omega)
    (hH : ∀n,HarmonicOnNhd (U n) Omega)
    (hbound : ∀K : Set ℂ,IsCompact K → K⊆Omega →
      ∃C : ℝ,∀n,∀z∈K,‖U n z‖≤C) : EquicontinuousOn U Omega := by
  intro x hx
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hO x hx
  let r : ℝ := eps/4
  have hr : 0<r := by dsimp [r];positivity
  have hclosed : closedBall x (2*r)⊆Omega := by
    intro z hz
    apply hball
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by dsimp [r];linarith))
  obtain ⟨M,hM⟩ := hbound (closedBall x (2*r)) (isCompact_closedBall x (2*r)) hclosed
  have hlocal (n : ℕ) : HarmonicOnNhd (U n) (ball x (2*r)) :=
    (hH n).mono (ball_subset_closedBall.trans hclosed)
  have hLip := fun n => (hlocal n).lipschitzOnWith_ball_of_norm_le
    (fun z hz => hM n z (ball_subset_closedBall hz))
  exact (equicontinuousAt_of_common_local_lipschitz hr hLip).equicontinuousWithinAt Omega

theorem exists_actual_locally_uniform_harmonic_subsequence
    {U : ℕ → ℂ → ℝ} {Omega : Set ℂ} (hO : IsOpen Omega)
    (hH : ∀n,HarmonicOnNhd (U n) Omega)
    (hbound : ∀K : Set ℂ,IsCompact K → K⊆Omega →
      ∃C : ℝ,∀n,∀z∈K,‖U n z‖≤C) :
    ∃s : ℕ → ℕ,StrictMono s ∧∃V : ℂ → ℝ,ContinuousOn V Omega ∧
      HarmonicOnNhd V Omega ∧ TendstoLocallyUniformlyOn (fun n => U (s n)) V atTop Omega := by
  have hequi := equicontinuousOn_of_locally_bounded_harmonic hO hH hbound
  obtain ⟨s,hs,V,hVc,hconv⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn hO hequi (by
      intro x hx
      obtain ⟨M,hM⟩ := hbound {x} isCompact_singleton (singleton_subset_iff.mpr hx)
      exact ⟨Icc (-M) M,isCompact_Icc,fun n => abs_le.mp
        (by simpa only [Real.norm_eq_abs] using hM n x (mem_singleton x))⟩)
  exact ⟨s,hs,V,hVc,TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn hO
    (Eventually.of_forall fun n => hH (s n)) hconv,hconv⟩

theorem exists_actual_harmonic_majorant_of_pointwise_limit
    {U : ℕ → ℂ → ℝ} {Omega : Set ℂ} (hO : IsOpen Omega)
    (hH : ∀n,HarmonicOnNhd (U n) Omega)
    (hU0 : ∀n,∀z∈Omega,0≤U n z)
    (hbound : ∀K : Set ℂ,IsCompact K → K⊆Omega →
      ∃C : ℝ,∀n,∀z∈K,U n z≤C)
    {a : ℕ → ℂ → ℝ} {b : ℂ → ℝ}
    (hlim : ∀z∈Omega,Tendsto (fun n => a n z) atTop (𝓝 (b z)))
    (hmaj : ∀n,∀z∈Omega,a n z≤U n z) :
    ∃V : ℂ → ℝ,HarmonicOnNhd V Omega ∧ (∀z∈Omega,0≤V z) ∧
      ∀z∈Omega,b z≤V z := by
  have hnorm : ∀K : Set ℂ,IsCompact K → K⊆Omega →
      ∃C : ℝ,∀n,∀z∈K,‖U n z‖≤C := by
    intro K hK hKO
    obtain ⟨C,hC⟩ := hbound K hK hKO
    exact ⟨C,fun n z hz => (Real.norm_of_nonneg (hU0 n z (hKO hz))).trans_le (hC n z hz)⟩
  obtain ⟨s,hs,V,hVc,hVH,hconv⟩ :=
    exists_actual_locally_uniform_harmonic_subsequence hO hH hnorm
  refine ⟨V,hVH,?_,?_⟩
  · intro z hz
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at hz)
      (Eventually.of_forall fun n => hU0 (s n) z hz)
  · intro z hz
    exact le_of_tendsto_of_tendsto ((hlim z hz).comp hs.tendsto_atTop)
      (hconv.tendsto_at hz) (Eventually.of_forall fun n => hmaj (s n) z hz)

#print axioms equicontinuousOn_of_locally_bounded_harmonic
#print axioms exists_actual_locally_uniform_harmonic_subsequence
#print axioms exists_actual_harmonic_majorant_of_pointwise_limit

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
