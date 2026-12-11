module

public import Cantor.InverseSpectral.Comb.VaryingFinite.QuarterClosure

/-! # A common actual corner modulus forces endpoint convergence

Convergence at interior points, together with a common modulus at the
corners, makes the corner values Cauchy. Their actual limit is the genuine
boundary limit of the limiting inverse. No endpoint convergence is an
input to this compactness step.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem exists_tendsto_corner_of_common_modulus
    {s : Set ℂ} {p : ℂ} (hp : p ∈ closure s)
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {v : ℕ → ℂ} {omega : ℂ → ℝ}
    (hpoint : ∀ z ∈ s, Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (homega : Tendsto omega (𝓝[s] p) (𝓝 0))
    (hmod : ∀ n z, z ∈ s → ‖f n z-v n‖ ≤ omega z) :
    ∃ V : ℂ, Tendsto v atTop (𝓝 V) ∧
      (∀ z ∈ s, ‖F z-V‖ ≤ omega z) ∧ Tendsto F (𝓝[s] p) (𝓝 V) := by
  haveI : (𝓝[s] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro epsilon hepsilon
    have he : 0 < epsilon/3 := by linarith
    have hsmall : ∀ᶠ z in 𝓝[s] p, omega z < epsilon/3 :=
      homega.eventually (gt_mem_nhds he)
    have hsmem : ∀ᶠ z in 𝓝[s] p, z ∈ s := self_mem_nhdsWithin
    obtain ⟨z,hzs,hz⟩ := (hsmem.and hsmall).exists
    obtain ⟨n0,hn0⟩ := Metric.cauchySeq_iff.mp (hpoint z hzs).cauchySeq (epsilon/3) he
    refine ⟨n0,fun m hm n hn => ?_⟩
    have hmz : dist (v m) (f m z) ≤ omega z := by
      simpa only [dist_eq_norm,norm_sub_rev] using hmod m z hzs
    have hnz : dist (f n z) (v n) ≤ omega z := by
      simpa only [dist_eq_norm] using hmod n z hzs
    calc
      dist (v m) (v n) ≤ dist (v m) (f m z)+dist (f m z) (v n) := dist_triangle _ _ _
      _ ≤ dist (v m) (f m z)+(dist (f m z) (f n z)+dist (f n z) (v n)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ < epsilon := by linarith [hn0 m hm n hn]
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  have hlimit (z : ℂ) (hz : z ∈ s) : ‖F z-V‖ ≤ omega z :=
    le_of_tendsto ((hpoint z hz).sub hV).norm (Eventually.of_forall (fun n => hmod n z hz))
  refine ⟨V,hV,hlimit,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [self_mem_nhdsWithin,homega.eventually (gt_mem_nhds hepsilon)] with z hz hs
  simpa only [dist_eq_norm] using (hlimit z hz).trans_lt hs

#print axioms exists_tendsto_corner_of_common_modulus

theorem tendsto_values_of_common_corner_bounds
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {v : ℕ → ℂ} {V : ℂ} {R C D : ℝ}
    (hR : 0 < R)
    (hpoint : ∀ z ∈ openQuarterDisk R, Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (hmod : ∀ n z, z ∈ openQuarterDisk R → ‖f n z-v n‖ ≤ C*‖z‖^2)
    (hFmod : ∀ z ∈ openQuarterDisk R, ‖F z-V‖ ≤ D*‖z‖^2) :
    Tendsto v atTop (𝓝 V) := by
  have hzero (A : ℝ) : Tendsto (fun z : ℂ => A*‖z‖^2)
      (𝓝[openQuarterDisk R] (0:ℂ)) (𝓝 0) := by
    have h := ((continuous_norm.tendsto (0:ℂ)).pow 2).const_mul A
    simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      h.mono_left nhdsWithin_le_nhds
  obtain ⟨W,hW,hbound,hlimit⟩ := exists_tendsto_corner_of_common_modulus
    (zero_mem_closure_openQuarterDisk hR) hpoint (hzero C) hmod
  have hlimzero : Tendsto (fun z => F z-V) (𝓝[openQuarterDisk R] (0:ℂ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ (hzero D)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hFmod z hz
  have hlimV : Tendsto F (𝓝[openQuarterDisk R] (0:ℂ)) (𝓝 V) := by
    simpa only [sub_add_cancel,zero_add] using hlimzero.add_const V
  haveI : (𝓝[openQuarterDisk R] (0:ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (zero_mem_closure_openQuarterDisk hR)
  have heq : W = V := tendsto_nhds_unique hlimit hlimV
  simpa only [heq] using hW

#print axioms tendsto_values_of_common_corner_bounds

end Cantor.InverseSpectral.Comb
