module

public import Cantor.InverseSpectral.InfiniteAbel.BoundaryLimitExtension
public import Cantor.InverseSpectral.InfiniteAbel.CoordinateCompactConvergence

/-! # Genuine boundary extension from eventual moduli, allowing moving carriers

Finite functions need not equal the limiting boundary data on the original
carrier. An actual eventual boundary modulus proves their boundary limits
and continuity of the interior limit's extension. Moving boundary centers
and moving boundary values transfer such a proved modulus to the original
point. These are geometric implications, not assumed estimates for a
corrected finite spectral family.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem tendsto_boundaryLimitExtension_of_eventual_modulus {F : ℕ → ℂ → ℝ}
    {Ω : Set ℂ} {b v : ℂ → ℝ} (hconv : TendstoLocallyUniformlyOn F v atTop Ω)
    (hmod : ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon) (z : ℂ) :
    Tendsto (fun n => F n z) atTop (𝓝 (boundaryLimitExtension Ω b v z)) := by
  classical
  by_cases hz : z ∈ Ω
  · simpa only [boundaryLimitExtension, ite_eq_left hz] using hconv.tendsto_at hz
  · rw [boundaryLimitExtension_eq_boundary hz]
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hsmall⟩ := hmod z hz epsilon hepsilon
    filter_upwards [hsmall] with n hn
    rw [Real.dist_eq]
    exact hn z (by simpa only [dist_self] using hdelta.le)

theorem continuous_boundaryLimitExtension_of_eventual_modulus {F : ℕ → ℂ → ℝ}
    {Ω : Set ℂ} {b v : ℂ → ℝ} (hΩ : IsOpen Ω) (hv : ContinuousOn v Ω)
    (hconv : TendstoLocallyUniformlyOn F v atTop Ω)
    (hmod : ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon) :
    Continuous (boundaryLimitExtension Ω b v) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · have heq : boundaryLimitExtension Ω b v =ᶠ[𝓝 x] v := by
      filter_upwards [hΩ.mem_nhds hx] with z hz
      simp only [boundaryLimitExtension, ite_eq_left hz]
    exact ((hv x hx).continuousAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq heq
  · rw [Metric.continuousAt_iff]
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hsmall⟩ := hmod x hx (epsilon/2) (half_pos hepsilon)
    refine ⟨delta, hdelta, fun z hz => ?_⟩
    have hlim := ((tendsto_boundaryLimitExtension_of_eventual_modulus hconv hmod z).sub_const (b x)).abs
    have hle : |boundaryLimitExtension Ω b v z-b x| ≤ epsilon/2 :=
      le_of_tendsto hlim (hsmall.mono (fun n hn => (hn z hz.le).le))
    rw [boundaryLimitExtension_eq_boundary hx, Real.dist_eq]
    exact hle.trans_lt (by linarith)

theorem tendstoLocallyUniformly_of_interior_and_eventual_boundary_modulus
    {F : ℕ → ℂ → ℝ} {Ω : Set ℂ} {f b : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hf : Continuous f) (hconv : TendstoLocallyUniformlyOn F f atTop Ω)
    (htrace : ∀ x ∉ Ω, f x = b x)
    (hmod : ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon) :
    TendstoLocallyUniformly F f atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  apply (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf.continuousOn).mpr
  intro x _
  by_cases hx : x ∈ Ω
  · exact (hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf.continuousOn).mp hconv x hx
  · rw [Metric.tendsto_nhds]
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hsmall⟩ := hmod x hx epsilon hepsilon
    have hfst : Tendsto (Prod.fst : (ℕ × ℂ) → ℕ) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
    have hsnd : Tendsto (Prod.snd : (ℕ × ℂ) → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    filter_upwards [hfst.eventually hsmall, hsnd.eventually (ball_mem_nhds x hdelta)] with p hn hp
    rw [htrace x hx, Real.dist_eq]
    exact hn p.2 (mem_ball.mp hp).le

theorem eventual_modulus_of_moving_centers {F : ℕ → ℂ → ℝ} {centers : ℕ → ℂ}
    {values : ℕ → ℝ} {x : ℂ} {b : ℝ}
    (hcenters : Tendsto centers atTop (𝓝 x)) (hvalues : Tendsto values atTop (𝓝 b))
    (hmod : ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z (centers n) ≤ delta → |F n z-values n| < epsilon) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b| < epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hsmall⟩ := hmod (epsilon/2) (half_pos hepsilon)
  refine ⟨delta/2, half_pos hdelta, ?_⟩
  have hc := Metric.tendsto_nhds.mp hcenters (delta/2) (half_pos hdelta)
  have hv := Metric.tendsto_nhds.mp hvalues (epsilon/2) (half_pos hepsilon)
  filter_upwards [hsmall, hc, hv] with n hn hcn hvn z hz
  have hdist : dist z (centers n) ≤ delta := by
    have ht := dist_triangle z x (centers n)
    rw [dist_comm x (centers n)] at ht
    linarith
  have hfirst := hn z hdist
  have hsecond : |values n-b| < epsilon/2 := by simpa only [Real.dist_eq] using hvn
  calc
    |F n z-b| = |(F n z-values n)+(values n-b)| := by congr 1; ring
    _ ≤ |F n z-values n|+|values n-b| := abs_add_le _ _
    _ < epsilon := by linarith

#print axioms tendsto_boundaryLimitExtension_of_eventual_modulus
#print axioms continuous_boundaryLimitExtension_of_eventual_modulus
#print axioms tendstoLocallyUniformly_of_interior_and_eventual_boundary_modulus
#print axioms eventual_modulus_of_moving_centers

end Cantor.InverseSpectral.InfiniteAbel
