module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicCompactness

/-! # A genuine continuous global limit from a common boundary modulus

The interior locally uniform limit is extended by the literal boundary
data. Pointwise convergence holds on the whole plane, and the actual
common boundary modulus proves continuity at every boundary point.
Harmonicity in the open domain is preserved by local equality.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

def boundaryLimitExtension (Ω : Set ℂ) (b v : ℂ→ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z∈Ω then v z else b z

theorem tendsto_boundaryLimitExtension_pointwise {F : ℕ→ℂ→ℝ} {Ω : Set ℂ} {b v : ℂ→ℝ}
    (hconv : TendstoLocallyUniformlyOn F v atTop Ω)
    (hb : ∀n,∀z∉Ω,F n z=b z) (z : ℂ) :
    Tendsto (fun n=>F n z) atTop (𝓝 (boundaryLimitExtension Ω b v z)) := by
  classical
  by_cases hz : z∈Ω
  · simpa only [boundaryLimitExtension,ite_eq_left hz] using hconv.tendsto_at hz
  · have heq : (fun n=>F n z)=fun _ : ℕ=>b z := funext (fun n=>hb n z hz)
    rw [heq]
    simpa only [boundaryLimitExtension,ite_eq_right hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>b z) atTop (𝓝 (b z)))

theorem boundaryLimitExtension_eq_boundary {Ω : Set ℂ} {b v : ℂ→ℝ} {z : ℂ} (hz : z∉Ω) :
    boundaryLimitExtension Ω b v z=b z := by simp [boundaryLimitExtension,hz]

theorem continuous_boundaryLimitExtension {F : ℕ→ℂ→ℝ} {Ω : Set ℂ} {b v : ℂ→ℝ}
    (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω)
    (hconv : TendstoLocallyUniformlyOn F v atTop Ω)
    (hb : ∀n,∀z∉Ω,F n z=b z)
    (hmod : ∀x∉Ω,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z x≤delta → |F n z-b x|<epsilon) :
    Continuous (boundaryLimitExtension Ω b v) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈Ω
  · have heq : boundaryLimitExtension Ω b v=ᶠ[𝓝 x]v := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      simp only [boundaryLimitExtension,ite_eq_left hz]
    exact ((hv x hx).continuousAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq heq
  · rw [Metric.continuousAt_iff]
    intro epsilon hepsilon
    obtain ⟨delta,hdelta,hδ⟩ := hmod x hx (epsilon/2) (by linarith)
    refine ⟨delta,hdelta,fun z hz=>?_⟩
    have hlim := (tendsto_boundaryLimitExtension_pointwise hconv hb z).sub_const (b x) |>.abs
    have hle : |boundaryLimitExtension Ω b v z-b x|≤epsilon/2 :=
      le_of_tendsto hlim (Eventually.of_forall (fun n=>(hδ n z hz.le).le))
    rw [boundaryLimitExtension_eq_boundary hx,Real.dist_eq]
    exact hle.trans_lt (by linarith)

theorem harmonicOnNhd_boundaryLimitExtension {Ω : Set ℂ} {b v : ℂ→ℝ}
    (hΩ : IsOpen Ω) (hv : HarmonicOnNhd v Ω) :
    HarmonicOnNhd (boundaryLimitExtension Ω b v) Ω := by
  intro x hx
  have heq : boundaryLimitExtension Ω b v=ᶠ[𝓝 x]v := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    simp only [boundaryLimitExtension,ite_eq_left hz]
  exact (harmonicAt_congr_nhds heq).2 (hv x hx)

#print axioms tendsto_boundaryLimitExtension_pointwise
#print axioms boundaryLimitExtension_eq_boundary
#print axioms continuous_boundaryLimitExtension
#print axioms harmonicOnNhd_boundaryLimitExtension

end Cantor.InverseSpectral.InfiniteAbel
