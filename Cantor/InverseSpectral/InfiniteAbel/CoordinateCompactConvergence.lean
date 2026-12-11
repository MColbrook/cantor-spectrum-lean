module

public import Cantor.InverseSpectral.InfiniteAbel.CoordinateConvergence

/-! # Genuine uniform coordinate convergence on closed physical gaps

The actual common boundary modulus controls joint index/point limits at
every spectral point. Together with the already proved interior locally
uniform convergence, this proves locally uniform convergence on the
entire plane, hence uniform convergence on each compact set, including
both endpoints of every original closed gap.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem tendstoLocallyUniformly_of_interior_and_boundary_modulus {F : ℕ→ℂ→ℝ}
    {f b : ℂ→ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : Continuous f)
    (hconv : TendstoLocallyUniformlyOn F f atTop Ω) (hboundary : ∀x∉Ω,f x=b x)
    (hmod : ∀x∉Ω,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z x≤delta → |F n z-b x|<epsilon) :
    TendstoLocallyUniformly F f atTop := by
  rw [←tendstoLocallyUniformlyOn_univ]
  apply (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf.continuousOn).mpr
  intro x _
  by_cases hx : x∈Ω
  · exact (hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hf.continuousOn).mp hconv x hx
  · rw [Metric.tendsto_nhds]
    intro epsilon hepsilon
    obtain ⟨delta,hdelta,hδ⟩ := hmod x hx epsilon hepsilon
    have hsnd : Tendsto (Prod.snd : (ℕ × ℂ) → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    filter_upwards [hsnd.eventually (ball_mem_nhds x hdelta)] with p hp
    rw [hboundary x hx,Real.dist_eq]
    exact hδ p.1 p.2 (mem_ball.mp hp).le

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀c∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))

theorem tendstoLocallyUniformly_prefixHarmonicCoordinate (j : ℕ) :
    TendstoLocallyUniformly (prefixHarmonicCoordinate enum D labels j)
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) atTop := by
  have hspec := infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden j
  apply tendstoLocallyUniformly_of_interior_and_boundary_modulus (isClosed_realCarrier hE).isOpen_compl
    hspec.1 (tendstoLocallyUniformlyOn_prefixHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j)
    (b:=harmonicCoordinateBoundary enum j) ?_ ?_
  · intro x hx
    exact hspec.2.2.2 x (by simpa only [mem_compl_iff,not_not] using hx)
  · intro ξ hξ epsilon hepsilon
    have hξE : ξ∈realCarrier E := by simpa only [mem_compl_iff,not_not] using hξ
    have hξreal : ξ=(ξ.re:ℂ) := Complex.ext (by simp) (by simp [hξE.1])
    obtain ⟨delta,hdelta,hδ⟩ := exists_prefixHarmonicCoordinate_boundary_modulus
      enum D labels ha hb hE hmin j hk hk1 (hden ξ.re hξE.2) hepsilon
    refine ⟨delta,hdelta,fun n z hz=>?_⟩
    exact hδ n z (by rw [←hξreal];simpa only [dist_eq_norm] using hz)

theorem tendstoUniformlyOn_prefixHarmonicCoordinate_compact (j : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (prefixHarmonicCoordinate enum D labels j)
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((tendstoLocallyUniformlyOn_univ.mpr
      (tendstoLocallyUniformly_prefixHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j)).mono
        (subset_univ K))

theorem tendstoUniformlyOn_prefixHarmonicCoordinate_closed_gap (j l : ℕ) :
    TendstoUniformlyOn (prefixHarmonicCoordinate enum D labels j)
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) atTop
      (Complex.ofReal '' Icc (enum l).left (enum l).right) :=
  tendstoUniformlyOn_prefixHarmonicCoordinate_compact hE hmin hU enum D labels ha hb hk hk1 hden j
    (isCompact_Icc.image Complex.continuous_ofReal)

#print axioms tendstoLocallyUniformly_of_interior_and_boundary_modulus
#print axioms tendstoLocallyUniformly_prefixHarmonicCoordinate
#print axioms tendstoUniformlyOn_prefixHarmonicCoordinate_compact
#print axioms tendstoUniformlyOn_prefixHarmonicCoordinate_closed_gap

end Cantor.InverseSpectral.InfiniteAbel
