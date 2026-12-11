module

public import Cantor.InverseSpectral.InfiniteAbel.SlitGluing
public import TauCeti.Analysis.Complex.RemovableSingularity

/-! # Constructed removal with the actual nonreal power bound

Canonical Tau Ceti relatively discrete Riemann patching constructs the
extension. Actual continuity of the given real majorant supplies the
local norm bounds; no extension, node continuity or zero-order premise
is assumed. The nonreal power bound survives at every real point.
The reused canonical theorem builds on Kudryashov's Mathlib removable
singularity proof and the Tau Ceti contributors' discrete patching.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti
open scoped Topology

theorem rpow_bound_at_of_nonreal_bound {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ→ℂ} {H : ℂ→ℝ} {beta : ℝ} (hb : 0<beta) {p : ℂ} (hp : p∈U)
    (hf : ContinuousAt f p) (hH : ContinuousAt H p)
    (hbound : ∀z∈U,z.im≠0 → ‖f z‖^beta≤H z) : ‖f p‖^beta≤H p := by
  by_cases hpi : p.im=0
  · have ht : Tendsto (fun y : ℝ=>p+(y : ℂ)*I) (𝓝[>] 0) (𝓝 p) := by
      simpa only [ofReal_zero,zero_mul,add_zero] using
        (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add p).mono_left nhdsWithin_le_nhds
    have hleft := ((hf.norm.rpow_const (Or.inr hb.le))).tendsto.comp ht
    have hright := hH.tendsto.comp ht
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [ht.eventually (hU.mem_nhds hp),self_mem_nhdsWithin] with y hyU hy
    apply hbound _ hyU
    simpa only [add_im,hpi,mul_I_im,ofReal_re,zero_add] using (ne_of_gt hy)
  · exact hbound p hp hpi

theorem exists_analytic_extension_of_codiscrete_local_bounds
    {U S : Set ℂ} (hU : IsOpen U) (hS : Sᶜ∈codiscreteWithin U) {f : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (U\S))
    (hbound : ∀z∈U∩S,∃t∈𝓝 z,BddAbove (norm∘f '' (t\S))) :
    ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F U ∧ EqOn F f (U\S) := by
  obtain ⟨F,hF,heq⟩ := exists_differentiableOn_eqOn_sdiff_of_bddAbove hU hS hf.differentiableOn hbound
  exact ⟨F,hF.analyticOnNhd hU,heq⟩

theorem exists_analytic_extension_of_codiscrete_nonreal_rpow_bound
    {U S : Set ℂ} (hU : IsOpen U) (hS : Sᶜ∈codiscreteWithin U)
    (hreal : S⊆{z : ℂ|z.im=0}) {f : ℂ→ℂ} {H : ℂ→ℝ} {beta : ℝ}
    (hf : AnalyticOnNhd ℂ f (U\S)) (hb : 0<beta) (hH : ContinuousOn H U)
    (hbound : ∀z∈U,z.im≠0 → ‖f z‖^beta≤H z) :
    ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F U ∧ EqOn F f (U\S) ∧
      ∀z∈U,‖F z‖^beta≤H z := by
  have hfull : ∀z∈U\S,‖f z‖^beta≤H z := fun z hz=>
    rpow_bound_at_of_nonreal_bound hU hb hz.1 (hf z hz).continuousAt
      (hH.continuousAt (hU.mem_nhds hz.1)) hbound
  have hlocal : ∀p∈U∩S,∃t∈𝓝 p,BddAbove (norm∘f '' (t\S)) := by
    intro p hp
    obtain ⟨B,hB⟩ := (hH.continuousAt (hU.mem_nhds hp.1)).tendsto.norm.isBoundedUnder_le
    let t : Set ℂ := U∩{z : ℂ|‖H z‖≤B}
    have ht : t∈𝓝 p := inter_mem (hU.mem_nhds hp.1) hB
    refine ⟨t,ht,(max B 0)^beta⁻¹,?_⟩
    rintro a ⟨z,hz,rfl⟩
    have hzA : z∈U\S := ⟨hz.1.1,hz.2⟩
    have hHB : H z≤max B 0 := by
      have h := le_abs_self (H z)
      have hHz : ‖H z‖≤B := hz.1.2
      have hnorm : |H z|≤B := by simpa only [Real.norm_eq_abs] using hHz
      exact (h.trans hnorm).trans (le_max_left _ _)
    have hPower : ‖f z‖^beta≤max B 0 := (hfull z hzA).trans hHB
    have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) beta) hPower
      (inv_nonneg.mpr hb.le)
    rw [←Real.rpow_mul (norm_nonneg _),mul_inv_cancel₀ hb.ne',Real.rpow_one] at hRoot
    exact hRoot
  obtain ⟨F,hF,heq⟩ := exists_analytic_extension_of_codiscrete_local_bounds hU hS hf hlocal
  refine ⟨F,hF,heq,?_⟩
  intro z hz
  apply rpow_bound_at_of_nonreal_bound hU hb hz (hF z hz).continuousAt
    (hH.continuousAt (hU.mem_nhds hz))
  intro w hw hwi
  have hwA : w∈U\S := ⟨hw,fun hs=>hwi (hreal hs)⟩
  rw [heq hwA]
  exact hbound w hw hwi

#print axioms rpow_bound_at_of_nonreal_bound
#print axioms exists_analytic_extension_of_codiscrete_local_bounds
#print axioms exists_analytic_extension_of_codiscrete_nonreal_rpow_bound

end Cantor.InverseSpectral.InfiniteAbel
