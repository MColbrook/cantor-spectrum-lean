module

public import Cantor.InverseSpectral.InfiniteAbel.CenteredCompactBarriers
public import Cantor.InverseSpectral.InfiniteAbel.NegativePoleGreenMaxima

/-! # Actual regularity of bounded physical original Denjoy domains

The genuine negative-pole Green kernel is positive off its pole and
the original spectral carrier. Near every carrier point the pole is
absent, and actual harmonicity and zero boundary convergence give a
weak barrier. The checked generic Bouligand/radial-segment construction
then gives genuine strong barriers for every bounded disk minus the
original carrier, at any complex centre.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalGreen_negative_one_pos_off_pole {z : ℂ}
    (hzE : z ∈ (realCarrier E)ᶜ) (hz : z ≠ -1) : 0 < originalDenjoyGreen D (-1) z := by
  let w : ℂ := (z+1)⁻¹
  have hw : w ≠ 0 := inv_ne_zero (show z+1 ≠ 0 by intro h; apply hz; linear_combination h)
  have hwE : w ∈ (realCarrier (compactSpectrum E))ᶜ := by
    intro h
    have h' := (mem_compactCarrier_iff_kelvinCoordinate hw).mp h
    apply hzE
    simpa [kelvinCoordinate, w] using h'
  have hp := originalKelvinGreen_pos enum D labels ha hb hE hmin hU hk hk1 hden hwE
  simpa [originalKelvinGreen, kelvinCoordinate, w] using hp

theorem isWeakBarrier_originalNegativeGreen {xi : ℂ} (hxi : xi ∈ realCarrier E) :
    IsWeakBarrier (realCarrier E)ᶜ xi (originalDenjoyGreen D (-1)) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hpΩ : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hxiP : xi ≠ ((-1 : ℝ) : ℂ) := by intro h; exact hpΩ (h ▸ hxi)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_singleton.isOpen_compl)
    xi (show xi ∈ ({((-1 : ℝ) : ℂ)} : Set ℂ)ᶜ from hxiP)
  have hG := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hpΩ
  have hsub : (realCarrier E)ᶜ ∩ ball xi r ⊆ (realCarrier E)ᶜ \ {((-1 : ℝ) : ℂ)} :=
    fun z hz => ⟨hz.1, hball hz.2⟩
  refine ⟨⟨r, hr, (hG.neg.mono hsub).subharmonicOn,
    fun z hz => ?_⟩, ?_⟩
  · have hzp : z ≠ -1 := by
      have h := hball hz.2
      change z ≠ ((-1 : ℝ) : ℂ) at h
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using h
    exact originalGreen_negative_one_pos_off_pole enum D labels ha hb hE hmin hU hk hk1 hden hz.1 hzp
  · have ht := (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hpΩ hxiP).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[(realCarrier E)ᶜ] xi ≤ 𝓝 xi)
    simpa only [originalDenjoyGreen_zero_on_original enum D labels ha hb hmin (-1) hxi] using ht

theorem physicalDenjoyDomain_barriers (c : ℂ) (R : ℝ) :
    ∀ xi ∈ frontier (ball c R \ realCarrier E),
      ∃ s : ℂ → ℝ, IsBarrier (ball c R \ realCarrier E) xi s :=
  ball_sdiff_barriers_of_weak_carrier (isClosed_realCarrier hE)
    (fun xi hxi => ⟨originalDenjoyGreen D (-1),
      isWeakBarrier_originalNegativeGreen enum D labels ha hb hE hmin hU hk hk1 hden hxi⟩) c R

#print axioms originalGreen_negative_one_pos_off_pole
#print axioms isWeakBarrier_originalNegativeGreen
#print axioms physicalDenjoyDomain_barriers

end Cantor.InverseSpectral.InfiniteAbel
