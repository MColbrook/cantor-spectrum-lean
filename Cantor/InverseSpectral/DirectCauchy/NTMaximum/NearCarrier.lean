module

public import Cantor.InverseSpectral.DirectCauchy.NTMaximum.CarrierDeficit

/-! # Uniform full near-carrier bounds from actual half-plane Poisson bounds

The nearest carrier point and the carrier-free ball are constructed
from the genuine metric distance. Homogeneity is used only at radii
at most one. The conclusion is a full local upper bound at every
carrier point, with a fixed factor strictly below one when kappa>0.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem subharmonic_uniform_near_carrier_deficit
    {K : Set ℝ} (hK : IsClosed K) (hne : K.Nonempty)
    {kappa M : ℝ} (hk : 0≤kappa) (hM : 0≤M)
    (hden : ∀x∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball x r))
    {u : ℂ→ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (hpoisson : ∀z : ℂ,z.im≠0 →
      u z≤M*(1-(∫t in K,upperHalfPlanePoissonKernel (upperFold z) t)))
    {p : ℂ} (hp : p∈(realCarrier K)ᶜ)
    (hnear : infDist p (realCarrier K)≤2) :
    u p≤(1-kappa/(1024*Real.pi))*M := by
  have hclosed := isClosed_realCarrier hK
  have hneC : (realCarrier K).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨(x:ℂ),⟨by simp,by simpa using hx⟩⟩
  have hd : 0 < infDist p (realCarrier K) := (hclosed.notMem_iff_infDist_pos hneC).mp hp
  let r : ℝ := infDist p (realCarrier K)/2
  have hr : 0<r := half_pos hd
  have hr1 : r≤1 := by dsimp only [r];linarith
  obtain ⟨v,hv,hvmin⟩ := hclosed.exists_infDist_eq_dist hneC p
  have hvreal : (v.re:ℂ)=v := by apply Complex.ext <;> simp [hv.1]
  have hpx : ‖p-(v.re:ℂ)‖=2*r := by
    rw [hvreal,←dist_eq_norm,←hvmin]
    dsimp only [r]
    ring
  have hball : closedBall p r⊆(realCarrier K)ᶜ := by
    intro z hz hzK
    have hlow : infDist p (realCarrier K)≤dist p z := infDist_le_dist_of_mem hzK
    have hh : dist p z≤r := by simpa only [mem_closedBall,dist_comm] using hz
    dsimp only [r] at hh
    linarith
  exact subharmonic_deficit_of_near_carrier hK.measurableSet hr hk hM
    (hden v.re hv.2 r hr hr1) hpx
    (hu.mono (ball_subset_closedBall.trans hball)) (hu.continuousOn.mono hball)
    (fun z hz => hub z (hball (ball_subset_closedBall hz)))
    (fun z hz hz0 => hpoisson z hz0)

theorem eventually_subharmonic_carrier_deficit
    {K : Set ℝ} (hK : IsClosed K) {kappa M : ℝ} (hk : 0≤kappa) (hM : 0≤M)
    (hden : ∀x∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball x r))
    {u : ℂ→ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (hpoisson : ∀z : ℂ,z.im≠0 →
      u z≤M*(1-(∫t in K,upperHalfPlanePoissonKernel (upperFold z) t)))
    {c : ℝ} (hc : c∈K) :
    ∀ᶠp in 𝓝[(realCarrier K)ᶜ] (c:ℂ),u p≤(1-kappa/(1024*Real.pi))*M := by
  have hball : ∀ᶠp in 𝓝[(realCarrier K)ᶜ] (c:ℂ),p∈ball (c:ℂ) 1 := by
    have hb : ∀ᶠp in 𝓝 (c:ℂ),p∈ball (c:ℂ) 1 :=
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    exact hb.filter_mono nhdsWithin_le_nhds
  filter_upwards [hball,self_mem_nhdsWithin] with p hp hpK
  apply subharmonic_uniform_near_carrier_deficit hK ⟨c,hc⟩ hk hM hden hu hub hpoisson hpK
  have hcC : (c:ℂ)∈realCarrier K := ⟨by simp,by simpa using hc⟩
  have hh : infDist p (realCarrier K)≤dist p (c:ℂ) := infDist_le_dist_of_mem hcC
  have hp' : dist p (c:ℂ)<1 := hp
  linarith

#print axioms subharmonic_uniform_near_carrier_deficit
#print axioms eventually_subharmonic_carrier_deficit

end Cantor.InverseSpectral.DirectCauchy
