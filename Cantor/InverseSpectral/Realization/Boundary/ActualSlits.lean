module

public import Cantor.InverseSpectral.Realization.Boundary.CompleteExtension
public import Cantor.InverseSpectral.Realization.Boundary.GapSlitBoundary
public import Cantor.InverseSpectral.Realization.Boundary.SummableHeights

/-! # Exact closed original-gap images of the genuine spectral boundary map

The previously constructed closed Martin graph is now identified with
the actual complex boundary map, including both endpoints. These are
genuine upper-half-plane endpoint limits, using the proved full closed-half-
plane extension. Each original closed gap maps exactly onto its actual
closed vertical slit. Base positivity and separation are further theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

def infiniteSlitBase (Theta : ℂ→ℂ) (c : ℕ→ℝ) (j : ℕ) : ℝ :=
  (spectralLimitExtension Theta (c j:ℂ)).re

def infiniteSlitHeight (D : ∀n,FiniteGapData n) (c : ℕ→ℝ) (j : ℕ) : ℝ :=
  infiniteMartin D (c j:ℂ)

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
  {c : ℕ→ℝ} (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot

theorem actual_open_gap_boundary_eq_graph (j : ℕ) :
    ∀x∈(enum j).carrier,spectralLimitExtension Theta (x:ℂ)=
      spectralGapBoundary (infiniteMartin D) (infiniteSlitBase Theta c j) x := by
  obtain ⟨A,hA,hmatch,him,u,hu⟩ := exists_actual_spectral_gap_continuation enum D labels ha hb hG
    hE hmin hU hs hTheta hconv j
  have heq (x : ℝ) (hx : x∈(enum j).carrier) :
      spectralLimitExtension Theta (x:ℂ)=spectralGapBoundary (infiniteMartin D) u x :=
    tendsto_nhds_unique
      (tendsto_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv x)
      (tendsto_spectral_gap_boundary_of_continuation hA hmatch him hu hx)
  have hcOpen := criticalLimit_mem_gap enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot j
  have hubase : u=infiniteSlitBase Theta c j := by
    simpa [spectralGapBoundary,infiniteSlitBase] using (congrArg Complex.re (heq (c j) hcOpen)).symm
  intro x hx
  simpa only [hubase] using heq x hx

theorem actual_closed_gap_boundary_eq_graph (j : ℕ) :
    ∀x∈Icc (enum j).left (enum j).right,spectralLimitExtension Theta (x:ℂ)=
      spectralGapBoundary (infiniteMartin D) (infiniteSlitBase Theta c j) x := by
  have hrealcont : Continuous (fun x : ℝ => spectralLimitExtension Theta (x:ℂ)) :=
    (continuousOn_actual_spectralLimitExtension enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv).comp_continuous
      Complex.continuous_ofReal (fun _ => by simp)
  have hgraph := continuous_spectralGapBoundary
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden) (infiniteSlitBase Theta c j)
  have hclosed : IsClosed {x : ℝ|spectralLimitExtension Theta (x:ℂ)=
      spectralGapBoundary (infiniteMartin D) (infiniteSlitBase Theta c j) x} :=
    isClosed_eq hrealcont hgraph
  have hsub : Ioo (enum j).left (enum j).right⊆{x : ℝ|spectralLimitExtension Theta (x:ℂ)=
      spectralGapBoundary (infiniteMartin D) (infiniteSlitBase Theta c j) x} := by
    intro x hx
    exact actual_open_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hTheta hconv hc hroot j x hx
  have hclosure := closure_minimal hsub hclosed
  rw [closure_Ioo (enum j).left_lt_right.ne] at hclosure
  exact hclosure

theorem actual_closed_gap_spectral_slit_image (j : ℕ) :
    (fun x : ℝ => spectralLimitExtension Theta (x:ℂ)) '' Icc (enum j).left (enum j).right=
      {z : ℂ|z.re=infiniteSlitBase Theta c j ∧ 0≤z.im ∧ z.im≤ infiniteSlitHeight D c j} := by
  have heq := actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot j
  calc
    _=spectralGapBoundary (infiniteMartin D) (infiniteSlitBase Theta c j) '' Icc (enum j).left (enum j).right := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(heq x hx).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,heq x hx⟩
    _=_ := actual_closed_gap_slit_image enum D labels ha hb hG hE hmin hU hk hk1 hden hs hc hroot j _

theorem actual_spectral_gap_endpoints (j : ℕ) :
    spectralLimitExtension Theta ((enum j).left:ℂ)=(infiniteSlitBase Theta c j:ℂ) ∧
      spectralLimitExtension Theta ((enum j).right:ℂ)=(infiniteSlitBase Theta c j:ℂ) := by
  have heq := actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot j
  have hleft := heq (enum j).left ⟨le_rfl,(enum j).left_lt_right.le⟩
  have hright := heq (enum j).right ⟨(enum j).left_lt_right.le,le_rfl⟩
  have hMl := infiniteMartin_zero_on_original enum D labels ha hb hmin
    (z:=((enum j).left:ℂ)) ⟨by simp,(enum j).left_mem⟩
  have hMr := infiniteMartin_zero_on_original enum D labels ha hb hmin
    (z:=((enum j).right:ℂ)) ⟨by simp,(enum j).right_mem⟩
  constructor
  · simpa only [spectralGapBoundary,hMl,Complex.ofReal_zero,zero_mul,add_zero] using hleft
  · simpa only [spectralGapBoundary,hMr,Complex.ofReal_zero,zero_mul,add_zero] using hright

#print axioms actual_open_gap_boundary_eq_graph
#print axioms actual_closed_gap_boundary_eq_graph
#print axioms actual_closed_gap_spectral_slit_image
#print axioms actual_spectral_gap_endpoints

end Cantor.InverseSpectral.Realization.Boundary
