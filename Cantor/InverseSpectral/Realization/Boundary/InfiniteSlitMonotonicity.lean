module

public import Cantor.InverseSpectral.Realization.Boundary.CriticalHeightLimit

/-! # Actual monotone limiting half-gap traces

The genuine finite left/right slit increments and the actual moving
critical-root limits pass to the actual Martin limit. The critical tip
case uses the already proved maximality of its actual height. No branch
monotonicity or limiting derivative sign is a supplied hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set

theorem finiteMartin_left_mono {N : ℕ} (D : FiniteGapData N) (j : Fin N)
    {x y : ℝ} (hx : x∈Icc (D.left j) (D.criticalRoot j))
    (hy : y∈Icc (D.left j) (D.criticalRoot j)) (hxy : x≤y) :
    D.finiteMartin (x:ℂ)≤D.finiteMartin (y:ℂ) := by
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_left_increment j hy hx hxy
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero] at him
  rw [D.finiteMartin_eq_im (by simp),D.finiteMartin_eq_im (by simp),
    D.finiteQuasimomentumExtension_ofReal,D.finiteQuasimomentumExtension_ofReal]
  linarith

theorem finiteMartin_right_antimono {N : ℕ} (D : FiniteGapData N) (j : Fin N)
    {x y : ℝ} (hx : x∈Icc (D.criticalRoot j) (D.right j))
    (hy : y∈Icc (D.criticalRoot j) (D.right j)) (hxy : x≤y) :
    D.finiteMartin (y:ℂ)≤D.finiteMartin (x:ℂ) := by
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_right_increment j hy hx hxy
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,mul_neg,mul_one,mul_zero,
    neg_zero,zero_mul,add_zero] at him
  rw [D.finiteMartin_eq_im (by simp),D.finiteMartin_eq_im (by simp),
    D.finiteQuasimomentumExtension_ofReal,D.finiteQuasimomentumExtension_ofReal]
  linarith

end Cantor.InverseSpectral.Realization.FiniteGapData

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
  {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
  (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))

include ha hb hG hE hmin hU hk hk1 hden hs hc hroot

theorem infiniteMartin_monotone_left_half_gap (j : ℕ) :
    MonotoneOn (fun x : ℝ => infiniteMartin D (x:ℂ)) (Icc (enum j).left (c j)) := by
  intro x hx y hy hxy
  by_cases hyc : y=c j
  · rw [hyc]
    exact infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hroot j ⟨hx.1,hx.2.trans (hc j).2⟩
  · have hyc' : y<c j := lt_of_le_of_ne hy.2 hyc
    have hlimx := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (x:ℂ)).comp hs.tendsto_atTop
    have hlimy := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (y:ℂ)).comp hs.tendsto_atTop
    apply le_of_tendsto_of_tendsto hlimx hlimy
    filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop j),
      (hroot j).eventually (lt_mem_nhds hyc')] with n hn hny
    have hcrit : y≤(D (s n)).criticalRoot (labels (s n) ⟨j,hn⟩) := by
      simpa only [extendedCriticalRoot,dif_pos hn] using hny.le
    apply (D (s n)).finiteMartin_left_mono (labels (s n) ⟨j,hn⟩) _ _ hxy
    · exact ⟨by simpa only [ha] using hx.1,hxy.trans hcrit⟩
    · exact ⟨by simpa only [ha] using hy.1,hcrit⟩

theorem infiniteMartin_antitone_right_half_gap (j : ℕ) :
    AntitoneOn (fun x : ℝ => infiniteMartin D (x:ℂ)) (Icc (c j) (enum j).right) := by
  intro x hx y hy hxy
  by_cases hxc : x=c j
  · rw [hxc]
    exact infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU hk hk1 hden
      hs hroot j ⟨(hc j).1.trans hy.1,hy.2⟩
  · have hxc' : c j<x := lt_of_le_of_ne hx.1 (Ne.symm hxc)
    have hlimx := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (x:ℂ)).comp hs.tendsto_atTop
    have hlimy := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (y:ℂ)).comp hs.tendsto_atTop
    apply le_of_tendsto_of_tendsto hlimy hlimx
    filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop j),
      (hroot j).eventually (gt_mem_nhds hxc')] with n hn hnx
    have hcrit : (D (s n)).criticalRoot (labels (s n) ⟨j,hn⟩)≤x := by
      simpa only [extendedCriticalRoot,dif_pos hn] using hnx.le
    apply (D (s n)).finiteMartin_right_antimono (labels (s n) ⟨j,hn⟩) _ _ hxy
    · exact ⟨hcrit,by simpa only [hb] using hx.2⟩
    · exact ⟨hcrit.trans hxy,by simpa only [hb] using hy.2⟩

#print axioms infiniteMartin_monotone_left_half_gap
#print axioms infiniteMartin_antitone_right_half_gap

end Cantor.InverseSpectral.Realization.Boundary

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteMartin_left_mono
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteMartin_right_antimono
