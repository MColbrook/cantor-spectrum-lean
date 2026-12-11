module

public import Cantor.InverseSpectral.Comb.Symmetric.BoundedGapBoundary
public import Cantor.InverseSpectral.Comb.Symmetric.SlitSideConvergence
public import Cantor.InverseSpectral.Comb.KernelSubsequence

/-! # A genuine nondegenerate endpoint limit gives the actual real plateau

Strict interior points of a limiting physical gap have a common full
disc in every sufficiently late actual reflected gap strip. The bounded
reciprocal argument proves convergence at these real points. The actual
finite slit-base identity therefore passes to the known original map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

theorem re_boundary_eq_of_moving_gap_limits {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) (j : ∀n,Fin (k n)) {A : ℂ → ℂ} {a b u : ℝ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAim : ∀x : ℝ,0≤(A (x:ℂ)).im)
    (hl : Tendsto (fun n => (D n).left (j n)) atTop (𝓝 a))
    (hr : Tendsto (fun n => (D n).right (j n)) atTop (𝓝 b))
    (hu : Tendsto (fun n => (D n).finiteSlitBase (j n)) atTop (𝓝 u))
    {x : ℝ} (hx : x∈Ioo a b) : (A (x:ℂ)).re=u := by
  let R : ℝ := min (x-a) (b-x)/4
  have hR : 0<R := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hRa : 4*R≤x-a := by dsimp only [R];linarith [min_le_left (x-a) (b-x)]
  have hRb : 4*R≤b-x := by dsimp only [R];linarith [min_le_right (x-a) (b-x)]
  have hla : a<x-2*R := by linarith
  have hrb : x+2*R<b := by linarith
  have hevent : ∀ᶠ n in atTop,(D n).left (j n)<x-2*R ∧ x+2*R<(D n).right (j n) :=
    (hl.eventually (gt_mem_nhds hla)).and (hr.eventually (lt_mem_nhds hrb))
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hevent
  have hshift : StrictMono (fun n : ℕ => n+n0) := fun i j hij => Nat.add_lt_add_right hij n0
  have hball (n : ℕ) : ball (x:ℂ) R⊆
      {z : ℂ|z.re∈Ioo ((D (n+n0)).left (j (n+n0))) ((D (n+n0)).right (j (n+n0)))} := by
    intro z hz
    have hn : ‖z-(x:ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hz
    have hre := abs_le.mp (Complex.abs_re_le_norm (z-(x:ℂ)))
    simp only [Complex.sub_re,Complex.ofReal_re] at hre
    have hends := hn0 (n+n0) (Nat.le_add_left _ _)
    constructor <;> linarith [hre.1,hre.2,hends.1,hends.2]
  have hboundary := tendsto_boundary_of_common_physical_gap (fun n => D (n+n0))
    (fun n => j (n+n0)) hR hball (locallyUniform_subsequence hconv hshift.tendsto_atTop)
    hAc (add_I_ne_zero_and_norm_inv_le_one (hAim x)).1
  have hreal : Tendsto (fun n => (D (n+n0)).finiteSlitBase (j (n+n0))) atTop (𝓝 (A (x:ℂ)).re) := by
    have hre := hboundary.re
    apply hre.congr'
    filter_upwards with n
    rw [(D (n+n0)).finiteQuasimomentumExtension_ofReal]
    exact ((D (n+n0)).finiteBoundary_mem_slit (j (n+n0))
      (Ioo_subset_Icc_self (hball n (mem_ball_self hR)))).1
  exact tendsto_nhds_unique hreal (hu.comp hshift.tendsto_atTop)

#print axioms re_boundary_eq_of_moving_gap_limits

end Cantor.InverseSpectral.Comb
