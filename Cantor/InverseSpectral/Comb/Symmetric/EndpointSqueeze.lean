module

public import Cantor.InverseSpectral.Comb.Symmetric.RealPlateauFiber
public import Cantor.InverseSpectral.Comb.FiniteEndpointBudgetSharp
public import Mathlib.Topology.Sequences

/-! # Actual side approximation and real fibers force physical endpoint convergence

The genuine physical budget makes both endpoint sequences compact with
a bound independent of genus. Every cluster interval contains the true
gap by actual interior side approximation. Its nondegenerate interior
has the true slit-base plateau, so the exact original fiber forces the
reverse containment. Thus all cluster endpoints are the true endpoints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem tendsto_endpoints_of_actual_side_approximations {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) (j : ∀n,Fin (k n))
    {A : ℂ → ℂ} {a b c u G : ℝ} (hac : a<c) (hcb : c<b)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAim : ∀x : ℝ,0≤(A (x:ℂ)).im)
    (hfiber : ∀x : ℝ,(A (x:ℂ)).re=u ↔ x∈Icc a b)
    (hbase : ∀n,(D n).finiteSlitBase (j n)=u)
    (hG : ∀n,(∑l : Fin (k n),((D n).right l-(D n).left l))≤G)
    (hleft : ∀x∈Ioo a c,∃v : ℕ → ℝ,(∀n,(D n).left (j n)≤v n) ∧ Tendsto v atTop (𝓝 x))
    (hright : ∀x∈Ioo c b,∃v : ℕ → ℝ,(∀n,v n≤(D n).right (j n)) ∧ Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => ((D n).left (j n),(D n).right (j n))) atTop (𝓝 (a,b)) := by
  let S : ℝ := (u+Real.sqrt G)^2+G
  have hbounded (n : ℕ) : ((D n).left (j n),(D n).right (j n))∈Icc (0:ℝ) S ×ˢ Icc (0:ℝ) S := by
    have hb := (D n).right_le_base_sqrt_budget (hG n) (j n)
    rw [hbase] at hb
    refine ⟨⟨((D n).left_pos _).le,?_⟩,⟨((D n).left_pos _).le.trans ((D n).width_pos _).le,hb⟩⟩
    exact ((D n).width_pos _).le.trans hb
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨p,hp,ms,hms,hlim⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) S)).prod
    (isCompact_Icc : IsCompact (Icc (0:ℝ) S))).tendsto_subseq (fun n => hbounded (ns n))
  have hs : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
  have hl : Tendsto (fun n => (D (ns (ms n))).left (j (ns (ms n)))) atTop (𝓝 p.1) := by
    exact (continuous_fst.tendsto p).comp hlim
  have hr : Tendsto (fun n => (D (ns (ms n))).right (j (ns (ms n)))) atTop (𝓝 p.2) := by
    exact (continuous_snd.tendsto p).comp hlim
  have hpa : p.1≤a := by
    by_contra hn
    have hap : a<p.1 := lt_of_not_ge hn
    obtain ⟨x,hax,hx⟩ := exists_between (lt_min hac hap)
    obtain ⟨v,hv,hvlim⟩ := hleft x ⟨hax,hx.trans_le (min_le_left _ _)⟩
    have hbound : p.1≤x := le_of_tendsto_of_tendsto hl (hvlim.comp hs)
      (Eventually.of_forall (fun n => hv (ns (ms n))))
    exact (hx.trans_le (min_le_right _ _)).not_ge hbound
  have hbp : b≤p.2 := by
    by_contra hn
    have hpb : p.2<b := lt_of_not_ge hn
    obtain ⟨x,hx,hxb⟩ := exists_between (max_lt hcb hpb)
    obtain ⟨v,hv,hvlim⟩ := hright x ⟨(le_max_left _ _).trans_lt hx,hxb⟩
    have hbound : x≤p.2 := le_of_tendsto_of_tendsto (hvlim.comp hs) hr
      (Eventually.of_forall (fun n => hv (ns (ms n))))
    exact ((le_max_right _ _).trans_lt hx).not_ge hbound
  have hpp : p.1<p.2 := hpa.trans_lt ((hac.trans hcb).trans_le hbp)
  have hplateau (x : ℝ) (hx : x∈Ioo p.1 p.2) : (A (x:ℂ)).re=u := by
    apply re_boundary_eq_of_moving_gap_limits (fun n => D (ns (ms n)))
      (fun n => j (ns (ms n))) (locallyUniform_subsequence hconv hs) hAc hAim hl hr _ hx
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hbase (ns (ms n))).symm))
  have hap : a≤p.1 := by
    by_contra hn
    have hpa' : p.1<a := lt_of_not_ge hn
    obtain ⟨x,hpx,hxa⟩ := exists_between hpa'
    have hx : x∈Ioo p.1 p.2 := ⟨hpx,hxa.trans ((hac.trans hcb).trans_le hbp)⟩
    have h := (hfiber x).mp (hplateau x hx)
    exact hxa.not_ge h.1
  have hpb : p.2≤b := by
    by_contra hn
    have hbp' : b<p.2 := lt_of_not_ge hn
    obtain ⟨x,hbx,hxp⟩ := exists_between hbp'
    have hx : x∈Ioo p.1 p.2 := ⟨(hpa.trans_lt (hac.trans hcb)).trans hbx,hxp⟩
    have h := (hfiber x).mp (hplateau x hx)
    exact hbx.not_ge h.2
  have heq : p=(a,b) := Prod.ext (le_antisymm hpa hap) (le_antisymm hpb hbp)
  exact ⟨ms,by simpa only [heq,Function.comp_def] using hlim⟩

#print axioms tendsto_endpoints_of_actual_side_approximations

end Cantor.InverseSpectral.Comb
