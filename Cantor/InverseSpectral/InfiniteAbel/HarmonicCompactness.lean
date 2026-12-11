module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
public import TauCeti.Topology.ContinuousMap.Ascoli
public import TauCeti.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Actual harmonic compactness on increasing domains

Each fixed compact neighbourhood is eventually a genuine harmonicity
domain. The canonical harmonic interior Lipschitz estimate controls its
tail, and continuity controls the finite initial exceptions. Canonical
Arzela--Ascoli constructs a locally uniformly convergent subsequence;
the actual eventual-harmonic limit theorem proves harmonicity of its limit.
No normal-family subsequence or harmonic-limit oracle is an input.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem equicontinuousAt_of_common_local_lipschitz {F : ℕ→ℂ→ℝ} {x : ℂ}
    {r : ℝ} (hr : 0<r) {C : NNReal} (hLip : ∀n,LipschitzOnWith C (F n) (ball x r)) :
    EquicontinuousAt F x := by
  rw [Metric.equicontinuousAt_iff]
  intro epsilon hepsilon
  have hC : 0<(C:ℝ)+1 := by positivity
  refine ⟨min r (epsilon/((C:ℝ)+1)),lt_min hr (div_pos hepsilon hC),fun y hy n=>?_⟩
  have hyr : y∈ball x r := ball_subset_ball (min_le_left _ _) (mem_ball.mpr hy)
  have hyC : dist x y<epsilon/((C:ℝ)+1) := by
    rw [dist_comm]
    exact hy.trans_le (min_le_right _ _)
  have hmul := (lt_div_iff₀ hC).mp hyC
  have hdist := (hLip n).dist_le_mul x (mem_ball_self hr) y hyr
  have hd0 : 0≤dist x y := dist_nonneg
  nlinarith

theorem equicontinuousOn_of_locally_eventually_harmonic {F : ℕ→ℂ→ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : ∀n,ContinuousOn (F n) Ω) {M : ℝ}
    (hbound : ∀n,∀z∈Ω,‖F n z‖≤M)
    (hlocal : ∀x∈Ω,∃r>0,ball x (2*r)⊆Ω ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (F (n+n0)) (ball x (2*r))) :
    EquicontinuousOn F Ω := by
  intro x hx
  obtain ⟨r,hr,hsub,n0,harm⟩ := hlocal x hx
  have hLip := fun n=>(harm n).lipschitzOnWith_ball_of_norm_le
    (fun z hz=>hbound (n+n0) z (hsub hz))
  have htail := equicontinuousAt_of_common_local_lipschitz hr hLip
  have hfull := TauCeti.equicontinuousAt_of_equicontinuousAt_add n0 htail
    (fun n _=>(hc n x hx).continuousAt (hΩ.mem_nhds hx))
  exact hfull.equicontinuousWithinAt Ω

theorem exists_subseq_harmonic_of_locally_eventually_harmonic {F : ℕ→ℂ→ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : ∀n,ContinuousOn (F n) Ω) {M : ℝ}
    (hbound : ∀n,∀z∈Ω,‖F n z‖≤M)
    (hlocal : ∀x∈Ω,∃r>0,ball x (2*r)⊆Ω ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (F (n+n0)) (ball x (2*r))) :
    ∃phi : ℕ→ℕ,StrictMono phi ∧ ∃v : ℂ→ℝ,ContinuousOn v Ω ∧
      HarmonicOnNhd v Ω ∧ TendstoLocallyUniformlyOn (fun n=>F (phi n)) v atTop Ω := by
  have hequi := equicontinuousOn_of_locally_eventually_harmonic hΩ hc hbound hlocal
  obtain ⟨phi,hphi,v,hv,hconv⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn hΩ hequi (by
      intro x hx
      exact ⟨Icc (-M) M,isCompact_Icc,fun n=>abs_le.mp (by simpa only [Real.norm_eq_abs] using hbound n x hx)⟩)
  refine ⟨phi,hphi,v,hv,?_,hconv⟩
  intro x hx
  obtain ⟨r,hr,hsub,n0,harm⟩ := hlocal x hx
  have hevharm : ∀ᶠn in atTop,HarmonicOnNhd (F (phi n)) (ball x (2*r)) := by
    filter_upwards [hphi.tendsto_atTop.eventually (eventually_ge_atTop n0)] with n hn
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' hn
    rw [hm]
    exact harm m
  exact (TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball hevharm
    (hconv.mono hsub)) x (mem_ball_self (by positivity))

#print axioms equicontinuousAt_of_common_local_lipschitz
#print axioms equicontinuousOn_of_locally_eventually_harmonic
#print axioms exists_subseq_harmonic_of_locally_eventually_harmonic

end Cantor.InverseSpectral.InfiniteAbel
