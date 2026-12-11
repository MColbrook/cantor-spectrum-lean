module

public import Cantor.InverseSpectral.Realization.Boundary.ActualSlits
public import Cantor.InverseSpectral.Comb.BoundaryPlateau

/-! # Constructed genuine positive distinct infinite comb coordinates

The actual closed-half-plane spectral map has a nonnegative ordered real
boundary and zero imaginary values on the original spectral set. A plateau
containing any such zero contradicts the proved harmonic strong minimum
principle. Consequently every actual slit base is positive and distinct.
The already proved positive summable actual heights then construct genuine
countable comb data, without any coordinate or summability oracle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

theorem differentiableOn_spectralLimitExtension {Theta : ℂ→ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet) :
    DifferentiableOn ℂ (spectralLimitExtension Theta) upperHalfPlaneSet := by
  intro z hz
  have hd : HasDerivAt (spectralLimitExtension Theta) (deriv Theta z) z := by
    apply (hTheta.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact spectralLimitExtension_eq hTheta hw
  exact hd.differentiableAt.differentiableWithinAt

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
  (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
  (hquad : ∀z∈upperHalfPlaneSet,0<(Theta z).re ∧ 0<(Theta z).im)

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hquad

theorem actual_extension_boundary_geometry :
    ContinuousOn (spectralLimitExtension Theta) {z : ℂ|0≤z.im} ∧
      DifferentiableOn ℂ (spectralLimitExtension Theta) upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet,0<(spectralLimitExtension Theta z).im) ∧
      (∀x : ℝ,0≤(spectralLimitExtension Theta (x:ℂ)).re) ∧
      (∀x∈E,(spectralLimitExtension Theta (x:ℂ)).im=0) ∧
      Monotone (fun x : ℝ => (spectralLimitExtension Theta (x:ℂ)).re) := by
  have hcont := continuousOn_actual_spectralLimitExtension enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv
  have hrotcont : ContinuousOn (fun z => I*spectralLimitExtension Theta z) {z : ℂ|0≤z.im} :=
    continuousOn_const.mul hcont
  have hrotpos : ∀z∈upperHalfPlaneSet,0<(I*spectralLimitExtension Theta z).im := by
    intro z hz
    rw [spectralLimitExtension_eq hTheta hz]
    simpa using (hquad z hz).1
  refine ⟨hcont,differentiableOn_spectralLimitExtension hTheta,?_,?_,?_,
    monotone_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv⟩
  · intro z hz
    rw [spectralLimitExtension_eq hTheta hz]
    exact (hquad z hz).2
  · intro x
    simpa using Comb.im_nonneg_on_closed_of_im_pos hrotcont hrotpos (x:ℂ) (by simp)
  · intro x hx
    rw [actual_spectralLimitExtension_real_im enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv]
    exact infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,hx⟩

variable {c : ℕ→ℝ} (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))

include hc hroot

theorem actual_infiniteSlitBase_pos (j : ℕ) : 0< infiniteSlitBase Theta c j := by
  obtain ⟨hcont,hd,hpos,hnonneg,hzero,hmono⟩ := actual_extension_boundary_geometry enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hTheta hconv hquad
  have hcOpen := criticalLimit_mem_gap enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot j
  have hcpos : 0<c j := lt_of_le_of_lt (hmin.2 (enum j).left_mem) hcOpen.1
  by_contra hneg
  have hbase : infiniteSlitBase Theta c j≤0 := not_lt.mp hneg
  have hline : ∀t∈Ioo (-1:ℝ) (c j),(spectralLimitExtension Theta (t:ℂ)).re=0 := by
    intro t ht
    apply le_antisymm _ (hnonneg t)
    exact (hmono ht.2.le).trans hbase
  exact Comb.boundary_plateau_excludes_imaginary_zero hcont hd hpos hline
    (x:=0) ⟨by norm_num,hcpos⟩ (hzero 0 hmin.1)

theorem actual_infiniteSlitBase_injective : Function.Injective (infiniteSlitBase Theta c) := by
  obtain ⟨hcont,hd,hpos,hnonneg,hzero,hmono⟩ := actual_extension_boundary_geometry enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hTheta hconv hquad
  have hcOpen := criticalLimit_mem_gap enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot
  have hordered (j k : ℕ) (hjk : j≠k) (hck : c j<c k)
      (hbase : infiniteSlitBase Theta c j=infiniteSlitBase Theta c k) : False := by
    have hnotin : c k∉(enum j).carrier := by
      intro hx
      exact hjk (enum.injective (ComplementaryGap.eq_of_mem_inter hx (hcOpen k)))
    have hright : (enum j).right≤c k := by
      by_contra hneg
      exact hnotin ⟨(hcOpen j).1.trans hck,lt_of_not_ge hneg⟩
    have hrightne : (enum j).right≠c k := by
      intro heq
      exact (enum k).not_mem (hcOpen k) (heq ▸ (enum j).right_mem)
    have hxi : (enum j).right∈Ioo (c j) (c k) :=
      ⟨(hcOpen j).2,lt_of_le_of_ne hright hrightne⟩
    have hline : ∀t∈Ioo (c j) (c k),(spectralLimitExtension Theta (t:ℂ)).re=infiniteSlitBase Theta c j := by
      intro t ht
      apply le_antisymm
      · exact (hmono ht.2.le).trans_eq hbase.symm
      · exact hmono ht.1.le
    exact Comb.boundary_plateau_excludes_imaginary_zero hcont hd hpos hline hxi
      (hzero (enum j).right (enum j).right_mem)
  intro j k hbase
  by_contra hjk
  rcases lt_trichotomy (c j) (c k) with hlt | heq | hgt
  · exact hordered j k hjk hlt hbase
  · have hsame : enum j=enum k := ComplementaryGap.eq_of_mem_inter (hcOpen j)
      (by rw [heq];exact hcOpen k)
    exact hjk (enum.injective hsame)
  · exact hordered k j (Ne.symm hjk) hgt hbase.symm

def actualInfiniteCombData : Comb.Data ℕ where
  position := infiniteSlitBase Theta c
  height := infiniteSlitHeight D c
  position_pos := actual_infiniteSlitBase_pos enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hquad hc hroot
  position_injective := actual_infiniteSlitBase_injective enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hquad hc hroot
  height_nonneg := fun j => (infiniteMartin_criticalLimit_pos enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j).le
  height_summable := (summable_actual_limiting_slit_heights enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot).1

#print axioms differentiableOn_spectralLimitExtension
#print axioms actual_extension_boundary_geometry
#print axioms actual_infiniteSlitBase_pos
#print axioms actual_infiniteSlitBase_injective
#print axioms actualInfiniteCombData

end Cantor.InverseSpectral.Realization.Boundary
