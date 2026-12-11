module

public import Cantor.InverseSpectral.Realization.Boundary.InfiniteSlitSideLimits
public import Cantor.InverseSpectral.Comb.Symmetric.CorrectedEndpointTails

/-! # The genuine original construction supplies every slit-access datum

The actual limiting critical roots and finite spectral prefixes construct
strict half-gap height ranges, true zero-height endpoints, and full
oriented inverse-side limits. These are conclusions of the original
construction, not extra assumptions on corrected finite spectra.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem original_slit_access_of_actual_prefixes {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {s : ℕ → ℕ} (hs : StrictMono s) {Theta : ℂ → ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
    {c : ℕ → ℝ} (hc : ∀j,c j∈Ioo (enum j).left (enum j).right)
    (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))
    (hinj : InjOn Theta upperHalfPlaneSet) (Pi : Comb.Data ℕ)
    (hmaps : MapsTo (spectralLimitExtension Theta) upperHalfPlaneSet Pi.domain)
    (hposition : ∀j,Pi.position j=infiniteSlitBase Theta c j)
    (hheight : ∀j,Pi.height j=infiniteSlitHeight D c j) :
    (∀j,spectralLimitExtension Theta ((enum j).left:ℂ)=(Pi.position j:ℂ)) ∧
    (∀j,spectralLimitExtension Theta ((enum j).right:ℂ)=(Pi.position j:ℂ)) ∧
    (∀j,∀x∈Ioo (enum j).left (c j),
      (spectralLimitExtension Theta (x:ℂ)).im∈Ioo 0 (Pi.height j)) ∧
    (∀j,∀x∈Ioo (c j) (enum j).right,
      (spectralLimitExtension Theta (x:ℂ)).im∈Ioo 0 (Pi.height j)) ∧
    (∀j,∀x∈Ioo (enum j).left (c j),Tendsto
      (invFunOn (spectralLimitExtension Theta) upperHalfPlaneSet)
      (𝓝[{w : ℂ|w.re<Pi.position j}] (spectralLimitExtension Theta (x:ℂ))) (𝓝 (x:ℂ))) ∧
    (∀j,∀x∈Ioo (c j) (enum j).right,Tendsto
      (invFunOn (spectralLimitExtension Theta) upperHalfPlaneSet)
      (𝓝[{w : ℂ|Pi.position j<w.re}] (spectralLimitExtension Theta (x:ℂ))) (𝓝 (x:ℂ))) := by
  have hcClosed : ∀j,c j∈Icc (enum j).left (enum j).right := fun j => Ioo_subset_Icc_self (hc j)
  have hleftzero (j : ℕ) : infiniteMartin D ((enum j).left:ℂ)=0 :=
    infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,(enum j).left_mem⟩
  have hrightzero (j : ℕ) : infiniteMartin D ((enum j).right:ℂ)=0 :=
    infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,(enum j).right_mem⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j
    have h := actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hTheta hconv hcClosed hroot j (enum j).left
      ⟨le_rfl,(enum j).left_lt_right.le⟩
    simpa only [spectralGapBoundary,hleftzero,Complex.ofReal_zero,zero_mul,add_zero,←hposition] using h
  · intro j
    have h := actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hTheta hconv hcClosed hroot j (enum j).right
      ⟨(enum j).left_lt_right.le,le_rfl⟩
    simpa only [spectralGapBoundary,hrightzero,Complex.ofReal_zero,zero_mul,add_zero,←hposition] using h
  · intro j x hx
    rw [actual_spectralLimitExtension_real_im enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hTheta hconv x,hheight j]
    change 0 < infiniteMartin D (x:ℂ) ∧ infiniteMartin D (x:ℂ) < infiniteMartin D (c j:ℂ)
    have hstrict := infiniteMartin_strictMono_left_half_gap enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hcClosed hroot hTheta hconv hinj j
    have hlo := hstrict (show (enum j).left∈Icc (enum j).left (c j) from ⟨le_rfl,(hc j).1.le⟩)
      (Ioo_subset_Icc_self hx) hx.1
    have hhi := hstrict (Ioo_subset_Icc_self hx)
      (show c j∈Icc (enum j).left (c j) from ⟨(hc j).1.le,le_rfl⟩) hx.2
    change infiniteMartin D ((enum j).left:ℂ) < infiniteMartin D (x:ℂ) at hlo
    rw [hleftzero] at hlo
    exact ⟨hlo,hhi⟩
  · intro j x hx
    rw [actual_spectralLimitExtension_real_im enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hTheta hconv x,hheight j]
    change 0 < infiniteMartin D (x:ℂ) ∧ infiniteMartin D (x:ℂ) < infiniteMartin D (c j:ℂ)
    have hstrict := infiniteMartin_strictAnti_right_half_gap enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hcClosed hroot hTheta hconv hinj j
    have hlo := hstrict (Ioo_subset_Icc_self hx)
      (show (enum j).right∈Icc (c j) (enum j).right from ⟨(hc j).2.le,le_rfl⟩) hx.2
    have hhi := hstrict (show c j∈Icc (c j) (enum j).right from ⟨le_rfl,(hc j).2.le⟩)
      (Ioo_subset_Icc_self hx) hx.1
    change infiniteMartin D ((enum j).right:ℂ) < infiniteMartin D (x:ℂ) at hlo
    rw [hrightzero] at hlo
    exact ⟨hlo,hhi⟩
  · intro j x hx
    exact tendsto_actual_original_inverse_left_half_gap enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hTheta hconv hcClosed hroot hinj Pi hmaps hposition hheight j hx
  · intro j x hx
    exact tendsto_actual_original_inverse_right_half_gap enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hTheta hconv hcClosed hroot hinj Pi hmaps hposition hheight j hx

#print axioms original_slit_access_of_actual_prefixes

end Cantor.InverseSpectral.Comb
