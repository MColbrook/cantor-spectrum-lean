module

public import Cantor.InverseSpectral.Realization.Boundary.ActualSlitDerivative
public import Cantor.InverseSpectral.Realization.Boundary.InfiniteSlitPreimages
public import Cantor.InverseSpectral.Realization.Boundary.ActualSlits

/-! # Constructed correctly oriented derivatives on both original half-gaps

The genuine analytic continuation agrees with the actual continuous
closed-half-plane spectral map. Strict limiting half-gap monotonicity,
the actual comb image, and Hopf's lemma prove a positive vertical speed
on the left branch and a negative vertical speed on the right branch.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  {s : ℕ→ℕ} (hs : StrictMono s)
  {Theta : ℂ→ℂ} (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv

theorem exists_actual_closed_gap_continuation (j : ℕ) :
    ∃P : ℂ→ℂ,AnalyticOnNhd ℂ P {z : ℂ|z.re∈(enum j).carrier} ∧
      EqOn P (spectralLimitExtension Theta)
        ({z : ℂ|z.re∈(enum j).carrier}∩{z : ℂ|0≤z.im}) ∧
      EqOn (fun z => (P z).im) (infiniteMartin D) {z : ℂ|z.re∈(enum j).carrier} ∧
      ∃u : ℝ,∀x∈(enum j).carrier,(P (x:ℂ)).re=u := by
  obtain ⟨P,hP,hmatch,him,u,hre⟩ :=
    exists_actual_spectral_gap_continuation enum D labels ha hb hG hE hmin hU hs hTheta hconv j
  have hreal (x : ℝ) (hx : x∈(enum j).carrier) : P (x:ℂ)=spectralLimitExtension Theta (x:ℂ) := by
    have hlimP : Tendsto P (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (P (x:ℂ))) :=
      ((hP (x:ℂ) (by simpa using! hx)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hlimTheta : Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (P (x:ℂ))) := by
      apply hlimP.congr'
      have hev : ∀ᶠz : ℂ in 𝓝 (x:ℂ),z.re∈(enum j).carrier :=
        (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
          (show (x:ℂ)∈{z : ℂ|z.re∈(enum j).carrier} by simpa using! hx)
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hz hzH
      exact hmatch ⟨hz,hzH⟩
    exact tendsto_nhds_unique hlimTheta
      (tendsto_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden
        hs hTheta hconv x)
  refine ⟨P,hP,?_,him,u,hre⟩
  intro z hz
  by_cases hzH : 0<z.im
  · exact (hmatch ⟨hz.1,hzH⟩).trans (spectralLimitExtension_eq hTheta hzH).symm
  · have hzim : z.im=0 := le_antisymm (not_lt.mp hzH) hz.2
    have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
    rw [hzr]
    exact hreal z.re hz.1

variable {c : ℕ→ℝ} (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))
  (hinj : InjOn Theta upperHalfPlaneSet) (Pi : Comb.Data ℕ)
  (hmaps : MapsTo (spectralLimitExtension Theta) upperHalfPlaneSet Pi.domain)
  (hposition : ∀j,Pi.position j=infiniteSlitBase Theta c j)
  (hheight : ∀j,Pi.height j=infiniteSlitHeight D c j)

include hc hroot hinj Pi hmaps hposition hheight

theorem exists_positive_original_left_boundary_derivative (j : ℕ) {x : ℝ}
    (hx : x∈Ioo (enum j).left (c j)) :
    ∃d : ℝ,0<d ∧ HasDerivAt (fun t : ℝ => spectralLimitExtension Theta (t:ℂ)) ((d:ℂ)*I) x := by
  have hxgap : x∈(enum j).carrier := ⟨hx.1,hx.2.trans_le (hc j).2⟩
  obtain ⟨P,hP,hmatch,him,u,hre⟩ :=
    exists_actual_closed_gap_continuation enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv j
  have hPi (t : ℝ) (ht : t∈(enum j).carrier) : P (t:ℂ)=spectralLimitExtension Theta (t:ℂ) :=
    hmatch ⟨by simpa using! ht,by simp⟩
  have hpx : (P (x:ℂ)).re=Pi.position j := by
    rw [hPi x hxgap,hposition j,
      actual_open_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot j x hxgap]
    simp [spectralGapBoundary]
  have hmx : (P (x:ℂ)).im<Pi.height j := by
    have hlt := infiniteMartin_strictMono_left_half_gap enum D labels ha hb hG hE hmin hU hk hk1
      hden hs hc hroot hTheta hconv hinj j ⟨hx.1.le,hx.2.le⟩ ⟨(hc j).1,le_rfl⟩ hx.2
    have hit : (P (x:ℂ)).im=infiniteMartin D (x:ℂ) := him (by simpa using! hxgap)
    simpa only [hit,hheight j,infiniteSlitHeight] using! hlt
  have hne := deriv_ne_zero_at_actual_comb_slit Pi j hP
    (fun z hz => hmatch ⟨hz.1,(show 0<z.im from hz.2).le⟩) hmaps hxgap hpx hmx
  have hmono := infiniteMartin_monotone_left_half_gap enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot j
  obtain ⟨d,hd,hder⟩ := exists_positive_vertical_derivative_of_monotone hP hxgap hre
    (fun t ht => him (by simpa using! ht)) (Icc_mem_nhds hx.1 hx.2) hmono hne
  refine ⟨d,hd,hder.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hxgap] with t ht
  exact (hPi t ht).symm

theorem exists_positive_original_right_boundary_derivative (j : ℕ) {x : ℝ}
    (hx : x∈Ioo (c j) (enum j).right) :
    ∃d : ℝ,0<d ∧ HasDerivAt (fun t : ℝ => spectralLimitExtension Theta (t:ℂ)) ((d:ℂ)*(-I)) x := by
  have hxgap : x∈(enum j).carrier := ⟨(hc j).1.trans_lt hx.1,hx.2⟩
  obtain ⟨P,hP,hmatch,him,u,hre⟩ :=
    exists_actual_closed_gap_continuation enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv j
  have hPi (t : ℝ) (ht : t∈(enum j).carrier) : P (t:ℂ)=spectralLimitExtension Theta (t:ℂ) :=
    hmatch ⟨by simpa using! ht,by simp⟩
  have hpx : (P (x:ℂ)).re=Pi.position j := by
    rw [hPi x hxgap,hposition j,
      actual_open_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot j x hxgap]
    simp [spectralGapBoundary]
  have hmx : (P (x:ℂ)).im<Pi.height j := by
    have hlt := infiniteMartin_strictAnti_right_half_gap enum D labels ha hb hG hE hmin hU hk hk1
      hden hs hc hroot hTheta hconv hinj j ⟨le_rfl,(hc j).2⟩ ⟨hx.1.le,hx.2.le⟩ hx.1
    have hit : (P (x:ℂ)).im=infiniteMartin D (x:ℂ) := him (by simpa using! hxgap)
    simpa only [hit,hheight j,infiniteSlitHeight] using! hlt
  have hne := deriv_ne_zero_at_actual_comb_slit Pi j hP
    (fun z hz => hmatch ⟨hz.1,(show 0<z.im from hz.2).le⟩) hmaps hxgap hpx hmx
  have hmono := infiniteMartin_antitone_right_half_gap enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot j
  obtain ⟨d,hd,hder⟩ := exists_negative_vertical_derivative_of_antitone hP hxgap hre
    (fun t ht => him (by simpa using! ht)) (Icc_mem_nhds hx.1 hx.2) hmono hne
  refine ⟨d,hd,hder.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hxgap] with t ht
  exact (hPi t ht).symm

#print axioms exists_actual_closed_gap_continuation
#print axioms exists_positive_original_left_boundary_derivative
#print axioms exists_positive_original_right_boundary_derivative

end Cantor.InverseSpectral.Realization.Boundary
