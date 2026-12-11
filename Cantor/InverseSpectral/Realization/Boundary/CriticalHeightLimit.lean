module

public import Cantor.InverseSpectral.Realization.Boundary.MartinSpectralIdentification

/-! # Genuine positive limiting slit heights and noncollapsed critical roots

Canonical Dini convergence on the entire plane allows moving evaluation at
the actual finite critical roots. Every retained gap has a positive Martin
witness, so its limiting maximum is positive. Since the actual endpoints
have zero Martin value, no limiting critical root collapses to an endpoint.
No positive-height or interior-root assumption is added.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteMartin_criticalRoot_eq_height (j : Fin N) :
    D.finiteMartin (D.criticalRoot j:ℂ)=D.finiteSlitHeight j := by
  rw [D.finiteMartin_eq_im (by simp),D.finiteQuasimomentumExtension_ofReal,
    D.finiteBoundary_critical]
  simp

theorem finiteMartin_gap_le_tip (j : Fin N) {x : ℝ}
    (hx : x∈Icc (D.left j) (D.right j)) :
    D.finiteMartin (x:ℂ)≤D.finiteMartin (D.criticalRoot j:ℂ) := by
  rw [D.finiteMartin_criticalRoot_eq_height,D.finiteMartin_eq_im (by simp),
    D.finiteQuasimomentumExtension_ofReal]
  exact (D.finiteBoundary_mem_slit j hx).2.2

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)
  {G : ℝ} (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)

def extendedSlitHeight (n j : ℕ) : ℝ :=
  (D n).finiteMartin (extendedCriticalRoot D labels (fun i => (enum i).left) n j:ℂ)

theorem extendedSlitHeight_eq {n j : ℕ} (hj : j<n) :
    extendedSlitHeight enum D labels n j=(D n).finiteSlitHeight (labels n ⟨j,hj⟩) := by
  simp only [extendedSlitHeight,extendedCriticalRoot,dif_pos hj]
  exact (D n).finiteMartin_criticalRoot_eq_height _

include ha hb hG

variable (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E, ∀r : ℝ, 0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include hE hmin hU hk hk1 hden

theorem tendsto_extendedSlitHeight {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hroot : ∀j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) (j : ℕ) :
    Tendsto (fun n => extendedSlitHeight enum D labels (s n) j) atTop
      (𝓝 (infiniteMartin D (c j:ℂ))) := by
  have hconv := tendstoLocallyUniformly_finiteMartin_infiniteMartin enum D labels ha hb hG
    hE hmin hU hk hk1 hden
  have hc : Tendsto (fun n => (extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j:ℂ)) atTop (𝓝 (c j:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hroot j)
  have hclose := (tendstoLocallyUniformly_iff_forall_tendsto.mp hconv (c j:ℂ)).comp
    (hs.tendsto_atTop.prodMk hc)
  exact ((continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden).continuousAt.tendsto.comp hc).congr_uniformity hclose

theorem infiniteMartin_gap_le_criticalLimit {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hroot : ∀j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))
    (j : ℕ) {x : ℝ} (hx : x∈Icc (enum j).left (enum j).right) :
    infiniteMartin D (x:ℂ) ≤ infiniteMartin D (c j:ℂ) := by
  have hxlim := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (x:ℂ)).comp
    hs.tendsto_atTop
  have htip := tendsto_extendedSlitHeight enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j
  apply le_of_tendsto_of_tendsto hxlim htip
  filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
  have hgap : x∈Icc ((D (s n)).left (labels (s n) ⟨j,hn⟩))
      ((D (s n)).right (labels (s n) ⟨j,hn⟩)) := by simpa only [ha,hb] using hx
  simpa only [extendedSlitHeight,extendedCriticalRoot,dif_pos hn,Function.comp_def] using!
    (D (s n)).finiteMartin_gap_le_tip (labels (s n) ⟨j,hn⟩) hgap

theorem infiniteMartin_criticalLimit_pos {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hroot : ∀j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) (j : ℕ) :
    0 < infiniteMartin D (c j:ℂ) := by
  obtain ⟨x,hx,hpos⟩ := exists_positive_infiniteMartin_in_gap enum D labels ha hb hG j
  exact hpos.trans_le (infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU
    hk hk1 hden hs hroot j (Ioo_subset_Icc_self hx))

theorem criticalLimit_mem_gap {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
    (hc : ∀j, c j∈Icc (enum j).left (enum j).right)
    (hroot : ∀j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) (j : ℕ) :
    c j∈Ioo (enum j).left (enum j).right := by
  have hpos := infiniteMartin_criticalLimit_pos enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j
  have hleft : c j≠(enum j).left := by
    intro heq
    have hzero := infiniteMartin_zero_on_original enum D labels ha hb hmin
      (z:=((enum j).left:ℂ)) ⟨by simp,(enum j).left_mem⟩
    rw [heq,hzero] at hpos
    exact (lt_irrefl 0) hpos
  have hright : c j≠(enum j).right := by
    intro heq
    have hzero := infiniteMartin_zero_on_original enum D labels ha hb hmin
      (z:=((enum j).right:ℂ)) ⟨by simp,(enum j).right_mem⟩
    rw [heq,hzero] at hpos
    exact (lt_irrefl 0) hpos
  exact ⟨lt_of_le_of_ne (hc j).1 hleft.symm,lt_of_le_of_ne (hc j).2 hright⟩

#print axioms extendedSlitHeight_eq
#print axioms tendsto_extendedSlitHeight
#print axioms infiniteMartin_gap_le_criticalLimit
#print axioms infiniteMartin_criticalLimit_pos
#print axioms criticalLimit_mem_gap

end Cantor.InverseSpectral.Realization.Boundary

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteMartin_criticalRoot_eq_height
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteMartin_gap_le_tip
