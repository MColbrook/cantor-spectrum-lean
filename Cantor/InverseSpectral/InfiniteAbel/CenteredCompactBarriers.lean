module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenBarriers

/-! # Genuine compact Denjoy barriers for arbitrary disk centres

The carrier weak barriers restrict to every disk-minus-carrier domain.
At an outer circle point, the translated radial exterior segment gives
an actual barrier. Canonical Bouligand regularity then supplies strong
barriers, with no restriction on the disk centre.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem ball_sdiff_barriers_of_weak_carrier {K : Set ℂ} (hK : IsClosed K)
    (hweak : ∀ ξ ∈ K, ∃ s : ℂ → ℝ, IsWeakBarrier Kᶜ ξ s) (c : ℂ) (R : ℝ) :
    ∀ ξ ∈ frontier (ball c R \ K), ∃ s : ℂ → ℝ, IsBarrier (ball c R \ K) ξ s := by
  have ho : IsOpen (ball c R \ K) := isOpen_ball.sdiff hK
  have hw : ∀ ξ ∈ frontier (ball c R \ K), ∃ s : ℂ → ℝ, IsWeakBarrier (ball c R \ K) ξ s := by
    intro ξ hξ
    rw [ho.frontier_eq] at hξ
    obtain ⟨hξcl, hξΩ⟩ := hξ
    by_cases hξR : ξ ∈ ball c R
    · have hξK : ξ ∈ K := by_contra fun hn => hξΩ ⟨hξR, hn⟩
      obtain ⟨s, hs⟩ := hweak ξ hξK
      exact ⟨s, hs.mono (fun _ hz => hz.2)⟩
    · have hR : dist ξ c = R := le_antisymm
        (mem_closedBall.mp (closure_mono sdiff_subset |>.trans closure_ball_subset_closedBall <| hξcl))
        (not_lt.mp hξR)
      have hξc : ξ ≠ c := by
        intro heq
        obtain ⟨x, hx⟩ := closure_nonempty_iff.mp ⟨ξ, hξcl⟩
        exact (dist_nonneg.trans_lt (mem_ball.mp hx.1)).ne' (by simpa [heq] using hR.symm)
      let η : ℂ := ξ+(ξ-c)
      have hηξ : η ≠ ξ := by
        intro heq
        apply hξc
        dsimp only [η] at heq
        linear_combination heq
      have hdis : Disjoint (segment ℝ ξ η) (ball c R \ K) := by
        apply disjoint_left.mpr
        intro y hy hyΩ
        rw [segment_eq_image'] at hy
        obtain ⟨theta, ⟨htheta0, _⟩, rfl⟩ := hy
        apply (not_lt.mpr (show R ≤ dist (ξ+theta • (η-ξ)) c from ?_)) (mem_ball.mp hyΩ.1)
        have heq : ξ+theta • (η-ξ)-c = (1+theta) • (ξ-c) := by dsimp only [η]; module
        rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [dist_eq_norm] at hR
        nlinarith [norm_nonneg (ξ-c)]
      obtain ⟨s, hs⟩ := exists_isBarrier_of_isPreconnected Complex.finrank_real_complex ho
        (convex_segment ξ η).isPreconnected (isCompact_segment ℝ ξ η).isBounded
        (left_mem_segment ℝ ξ η) (right_mem_segment ℝ ξ η) hηξ hdis
      exact ⟨s, hs.isWeakBarrier hξΩ⟩
  exact fun _ hξ => exists_isBarrier_of_forall_isWeakBarrier ho (isBounded_ball.subset sdiff_subset) hw hξ

theorem centeredCompactDenjoyDomain_barriers {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r))) (c : ℂ) (R : ℝ) :
    ∀ ξ ∈ frontier (ball c R \ realCarrier (compactSpectrum E)),
      ∃ s : ℂ → ℝ, IsBarrier (ball c R \ realCarrier (compactSpectrum E)) ξ s := by
  exact ball_sdiff_barriers_of_weak_carrier (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
    (fun ξ hξ => ⟨originalKelvinGreen D,
      isWeakBarrier_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden hξ⟩) c R

#print axioms ball_sdiff_barriers_of_weak_carrier
#print axioms centeredCompactDenjoyDomain_barriers

end Cantor.InverseSpectral.InfiniteAbel
