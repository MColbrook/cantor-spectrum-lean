module

public import Cantor.InverseSpectral.Realization.Boundary.GapContinuation

/-! # Actual open-gap boundary limits and the closed vertical slit graph

The continuation gives genuine upper-half-plane limits at every interior
gap point. Its real part is constant and its imaginary part is the actual
continuous Martin function. The latter vanishes at both original endpoints
and attains its positive maximum at the actual interior critical limit;
the resulting continuous closed-gap graph has exactly the full closed slit
as image. Full complex upper-half-plane limits at the endpoints are a
separate obligation, and are not asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

def spectralGapBoundary (M : ℂ→ℝ) (u : ℝ) (x : ℝ) : ℂ :=
  (u:ℂ)+(M (x:ℂ):ℂ)*I

theorem continuous_spectralGapBoundary {M : ℂ→ℝ} (hM : Continuous M) (u : ℝ) :
    Continuous (spectralGapBoundary M u) :=
  continuous_const.add ((Complex.continuous_ofReal.comp
    (hM.comp Complex.continuous_ofReal)).mul continuous_const)

theorem tendsto_spectral_gap_boundary_of_continuation {a b u : ℝ} {M : ℂ→ℝ}
    {Theta A : ℂ→ℂ} (hA : AnalyticOnNhd ℂ A {z : ℂ|z.re∈Ioo a b})
    (hmatch : EqOn A Theta ({z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet))
    (him : EqOn (fun z => (A z).im) M {z : ℂ|z.re∈Ioo a b})
    (hre : ∀x∈Ioo a b,(A (x:ℂ)).re=u) {x : ℝ} (hx : x∈Ioo a b) :
    Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (spectralGapBoundary M u x)) := by
  have hxU : (x:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by simpa only [mem_setOf_eq,Complex.ofReal_re] using! hx
  have hval : A (x:ℂ)=spectralGapBoundary M u x := by
    apply Complex.ext
    · simpa [spectralGapBoundary] using hre x hx
    · simpa [spectralGapBoundary] using him hxU
  have hlim : Tendsto A (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (A (x:ℂ))) :=
    ((hA (x:ℂ) hxU).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [hval] at hlim
  apply hlim.congr'
  have hev : ∀ᶠz : ℂ in 𝓝 (x:ℂ),z.re∈Ioo a b :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hxU
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzh
  exact hmatch ⟨hz,hzh⟩

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)
  {G : ℝ} (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)

include ha hb hG

theorem actual_closed_gap_slit_image (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
    (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) (j : ℕ) (u : ℝ) :
    spectralGapBoundary (infiniteMartin D) u '' Icc (enum j).left (enum j).right=
      {z : ℂ|z.re=u ∧ 0≤z.im ∧ z.im ≤ infiniteMartin D (c j:ℂ)} := by
  have hleft : infiniteMartin D ((enum j).left:ℂ)=0 :=
    infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,(enum j).left_mem⟩
  have hcont : Continuous (fun x : ℝ => infiniteMartin D (x:ℂ)) :=
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden).comp Complex.continuous_ofReal
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh := infiniteMartin_gap_le_criticalLimit enum D labels
      ha hb hG hE hmin hU hk hk1 hden hs hroot j hx
    change (spectralGapBoundary (infiniteMartin D) u x).re=u ∧
      0≤(spectralGapBoundary (infiniteMartin D) u x).im ∧
      (spectralGapBoundary (infiniteMartin D) u x).im ≤ infiniteMartin D (c j:ℂ)
    simpa [spectralGapBoundary] using! (show u=u ∧ 0≤ infiniteMartin D (x:ℂ) ∧
      infiniteMartin D (x:ℂ) ≤ infiniteMartin D (c j:ℂ) from ⟨rfl,infiniteMartin_nonneg D hG _,hh⟩)
  · intro hz
    have hval : z.im∈Icc (infiniteMartin D ((enum j).left:ℂ)) (infiniteMartin D (c j:ℂ)) := by
      simpa only [hleft,mem_Icc] using! hz.2
    obtain ⟨x,hx,hxz⟩ := intermediate_value_Icc (hc j).1 hcont.continuousOn hval
    refine ⟨x,⟨hx.1,hx.2.trans (hc j).2⟩,?_⟩
    apply Complex.ext
    · simpa [spectralGapBoundary] using hz.1.symm
    · simpa [spectralGapBoundary] using hxz

#print axioms continuous_spectralGapBoundary
#print axioms tendsto_spectral_gap_boundary_of_continuation
#print axioms actual_closed_gap_slit_image

end Cantor.InverseSpectral.Realization.Boundary
