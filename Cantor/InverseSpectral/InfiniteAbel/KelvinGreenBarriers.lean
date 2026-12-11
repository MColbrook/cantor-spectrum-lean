module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenPositive
public import TauCeti.Analysis.PDE.Perron.WeakBarrier
public import TauCeti.Analysis.PDE.Perron.Continuum

/-! # Genuine weak and strong barriers for the actual compact Denjoy domains

The constructed Green potential is strictly positive in the domain,
harmonic there and continuous with zero carrier values. It is therefore
a genuine weak barrier at every compact spectral point. At an outer
circle point an actual radial exterior segment supplies a barrier.
Canonical Bouligand weak-to-strong regularity gives actual barriers at
every boundary point of each bounded disk-minus-carrier domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def boundedCompactDenjoyDomain (E : Set ℝ) (R : ℝ) : Set ℂ :=
  ball 0 R \ realCarrier (compactSpectrum E)

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem isWeakBarrier_originalKelvinGreen {ξ : ℂ} (hξ : ξ ∈ realCarrier (compactSpectrum E)) :
    IsWeakBarrier (realCarrier (compactSpectrum E))ᶜ ξ (originalKelvinGreen D) := by
  have hG := harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden
  refine ⟨⟨1, one_pos, (hG.neg.mono inter_subset_left).subharmonicOn, fun z hz => ?_⟩, ?_⟩
  · exact originalKelvinGreen_pos enum D labels ha hb hE hmin hU hk hk1 hden hz.1
  · have hlim : Tendsto (originalKelvinGreen D) (𝓝[(realCarrier (compactSpectrum E))ᶜ] ξ)
        (𝓝 (originalKelvinGreen D ξ)) :=
      (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hξ] using hlim

theorem boundedCompactDenjoyDomain_weakBarriers (R : ℝ) :
    ∀ ξ ∈ frontier (boundedCompactDenjoyDomain E R),
      ∃ s : ℂ → ℝ, IsWeakBarrier (boundedCompactDenjoyDomain E R) ξ s := by
  have hΩ : IsOpen (boundedCompactDenjoyDomain E R) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  intro ξ hξ
  rw [hΩ.frontier_eq] at hξ
  obtain ⟨hξcl, hξΩ⟩ := hξ
  by_cases hξR : ξ ∈ ball (0 : ℂ) R
  · have hξK : ξ ∈ realCarrier (compactSpectrum E) := by_contra fun hn => hξΩ ⟨hξR, hn⟩
    exact ⟨originalKelvinGreen D,
      (isWeakBarrier_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden hξK).mono
        (fun z hz => hz.2)⟩
  · have hR : dist ξ (0 : ℂ) = R := le_antisymm
      (mem_closedBall.mp (closure_mono sdiff_subset |>.trans closure_ball_subset_closedBall <| hξcl))
      (not_lt.mp hξR)
    have hξ0 : ξ ≠ 0 := by
      intro heq
      obtain ⟨x, hx⟩ := closure_nonempty_iff.mp ⟨ξ, hξcl⟩
      exact (dist_nonneg.trans_lt (mem_ball.mp hx.1)).ne' (by simpa [heq] using hR.symm)
    have hdis : Disjoint (segment ℝ ξ (ξ+ξ)) (boundedCompactDenjoyDomain E R) := by
      apply disjoint_left.mpr
      intro y hy hyΩ
      rw [segment_eq_image'] at hy
      obtain ⟨theta, ⟨htheta0, _⟩, rfl⟩ := hy
      apply (not_lt.mpr (show R ≤ dist (ξ+theta • (ξ+ξ-ξ)) (0 : ℂ) from ?_)) (mem_ball.mp hyΩ.1)
      have heq : ξ+theta • (ξ+ξ-ξ) = (1+theta) • ξ := by module
      rw [heq, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [dist_zero_right] at hR
      nlinarith [norm_nonneg ξ]
    obtain ⟨s, hs⟩ := exists_isBarrier_of_isPreconnected Complex.finrank_real_complex hΩ
      (convex_segment ξ (ξ+ξ)).isPreconnected (isCompact_segment ℝ ξ (ξ+ξ)).isBounded
      (left_mem_segment ℝ ξ (ξ+ξ)) (right_mem_segment ℝ ξ (ξ+ξ)) (by simpa using hξ0) hdis
    exact ⟨s, hs.isWeakBarrier hξΩ⟩

theorem boundedCompactDenjoyDomain_barriers (R : ℝ) :
    ∀ ξ ∈ frontier (boundedCompactDenjoyDomain E R),
      ∃ s : ℂ → ℝ, IsBarrier (boundedCompactDenjoyDomain E R) ξ s := by
  have hΩ : IsOpen (boundedCompactDenjoyDomain E R) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  exact fun _ hξ => exists_isBarrier_of_forall_isWeakBarrier hΩ
    (isBounded_ball.subset sdiff_subset)
    (boundedCompactDenjoyDomain_weakBarriers enum D labels ha hb hE hmin hU hk hk1 hden R) hξ

theorem exists_boundedCompactDenjoy_harmonic_extension (R : ℝ) {f : ℂ → ℝ}
    (hf : ContinuousOn f (frontier (boundedCompactDenjoyDomain E R))) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (boundedCompactDenjoyDomain E R) ∧
      ContinuousOn u (closure (boundedCompactDenjoyDomain E R)) ∧
      EqOn u f (frontier (boundedCompactDenjoyDomain E R)) :=
  exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier
    (isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)))
    (isBounded_ball.subset sdiff_subset)
    (boundedCompactDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden R) hf

#print axioms isWeakBarrier_originalKelvinGreen
#print axioms boundedCompactDenjoyDomain_weakBarriers
#print axioms boundedCompactDenjoyDomain_barriers
#print axioms exists_boundedCompactDenjoy_harmonic_extension

end Cantor.InverseSpectral.InfiniteAbel
