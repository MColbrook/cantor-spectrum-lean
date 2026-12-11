module

public import Cantor.InverseSpectral.Realization.Boundary.VerticalTraceStrictness
public import Cantor.InverseSpectral.Realization.Boundary.GapContinuation

/-! # Constructed unique half-gap preimages of every original slit height

Finite half-gap monotonicity passes to the genuine Martin function.
Its actual holomorphic continuation and interior injectivity rule out
every plateau. The intermediate value theorem then constructs both
physical preimages of each height strictly between zero and the tip.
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
  {s : ℕ→ℕ} (hs : StrictMono s) {c : ℕ→ℝ}
  (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))
  {Theta : ℂ→ℂ} (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
  (hinj : InjOn Theta upperHalfPlaneSet)

include ha hb hG hE hmin hU hk hk1 hden hs hc hroot hTheta hconv hinj

theorem infiniteMartin_strictMono_left_half_gap (j : ℕ) :
    StrictMonoOn (fun x : ℝ => infiniteMartin D (x:ℂ)) (Icc (enum j).left (c j)) := by
  have hmono := infiniteMartin_monotone_left_half_gap enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hc hroot j
  obtain ⟨A,hA,hmatch,him,u,hre⟩ :=
    exists_actual_spectral_gap_continuation enum D labels ha hb hG hE hmin hU hs hTheta hconv j
  have hAi : InjOn A ({z : ℂ|z.re∈(enum j).carrier}∩upperHalfPlaneSet) := by
    intro z hz w hw heq
    exact hinj hz.2 hw.2 ((hmatch hz).symm.trans (heq.trans (hmatch hw)))
  intro x hx y hy hxy
  apply lt_of_le_of_ne (hmono hx hy hxy.le)
  intro heq
  apply vertical_trace_not_constant_interval hA.differentiableOn hre hAi hx.1
    (hy.2.trans (hc j).2) hxy (v:=infiniteMartin D (x:ℂ))
  intro t ht
  have hit : (A (t:ℂ)).im=infiniteMartin D (t:ℂ) := him (by
    simpa only [mem_setOf_eq,Complex.ofReal_re] using!
      (show t∈(enum j).carrier from ⟨hx.1.trans_lt ht.1,ht.2.trans_le (hy.2.trans (hc j).2)⟩))
  rw [hit]
  have htS : t∈Icc (enum j).left (c j) := ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  exact le_antisymm ((hmono htS hy ht.2.le).trans heq.symm.le) (hmono hx htS ht.1.le)

theorem infiniteMartin_strictAnti_right_half_gap (j : ℕ) :
    StrictAntiOn (fun x : ℝ => infiniteMartin D (x:ℂ)) (Icc (c j) (enum j).right) := by
  have hmono := infiniteMartin_antitone_right_half_gap enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hc hroot j
  obtain ⟨A,hA,hmatch,him,u,hre⟩ :=
    exists_actual_spectral_gap_continuation enum D labels ha hb hG hE hmin hU hs hTheta hconv j
  have hAi : InjOn A ({z : ℂ|z.re∈(enum j).carrier}∩upperHalfPlaneSet) := by
    intro z hz w hw heq
    exact hinj hz.2 hw.2 ((hmatch hz).symm.trans (heq.trans (hmatch hw)))
  intro x hx y hy hxy
  apply lt_of_le_of_ne (hmono hx hy hxy.le)
  intro heq
  apply vertical_trace_not_constant_interval hA.differentiableOn hre hAi ((hc j).1.trans hx.1)
    hy.2 hxy (v:=infiniteMartin D (x:ℂ))
  intro t ht
  have hit : (A (t:ℂ)).im=infiniteMartin D (t:ℂ) := him (by
    simpa only [mem_setOf_eq,Complex.ofReal_re] using!
      (show t∈(enum j).carrier from ⟨((hc j).1.trans hx.1).trans_lt ht.1,ht.2.trans_le hy.2⟩))
  rw [hit]
  have htS : t∈Icc (c j) (enum j).right := ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  exact le_antisymm (hmono hx htS ht.1.le) (heq.symm.le.trans (hmono htS hy ht.2.le))

theorem exists_unique_left_slit_preimage (j : ℕ) {t : ℝ}
    (ht : t∈Ioo 0 (infiniteMartin D (c j:ℂ))) :
    ∃!x : ℝ,x∈Ioo (enum j).left (c j) ∧ infiniteMartin D (x:ℂ)=t := by
  have hleft : infiniteMartin D ((enum j).left:ℂ)=0 :=
    infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,(enum j).left_mem⟩
  have hcont : Continuous (fun x : ℝ => infiniteMartin D (x:ℂ)) :=
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden).comp Complex.continuous_ofReal
  have hval : t∈Icc (infiniteMartin D ((enum j).left:ℂ)) (infiniteMartin D (c j:ℂ)) := by
    simpa only [hleft,mem_Icc] using! (show 0≤t ∧ t≤ infiniteMartin D (c j:ℂ) from ⟨ht.1.le,ht.2.le⟩)
  obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc (hc j).1 hcont.continuousOn hval
  change infiniteMartin D (x:ℂ)=t at hxt
  have hxleft : (enum j).left<x := lt_of_le_of_ne hx.1 (by
    intro heq
    rw [←heq,hleft] at hxt
    exact ht.1.ne' hxt.symm)
  have hxcrit : x<c j := lt_of_le_of_ne hx.2 (by
    intro heq
    rw [heq] at hxt
    exact ht.2.ne hxt.symm)
  refine ⟨x,⟨⟨hxleft,hxcrit⟩,hxt⟩,?_⟩
  intro y hy
  exact (infiniteMartin_strictMono_left_half_gap enum D labels ha hb hG hE hmin hU hk hk1
    hden hs hc hroot hTheta hconv hinj j).injOn ⟨hy.1.1.le,hy.1.2.le⟩ hx (hy.2.trans hxt.symm)

theorem exists_unique_right_slit_preimage (j : ℕ) {t : ℝ}
    (ht : t∈Ioo 0 (infiniteMartin D (c j:ℂ))) :
    ∃!x : ℝ,x∈Ioo (c j) (enum j).right ∧ infiniteMartin D (x:ℂ)=t := by
  have hright : infiniteMartin D ((enum j).right:ℂ)=0 :=
    infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,(enum j).right_mem⟩
  have hcont : Continuous (fun x : ℝ => infiniteMartin D (x:ℂ)) :=
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden).comp Complex.continuous_ofReal
  have hval : t∈Icc (infiniteMartin D ((enum j).right:ℂ)) (infiniteMartin D (c j:ℂ)) := by
    simpa only [hright,mem_Icc] using! (show 0≤t ∧ t≤ infiniteMartin D (c j:ℂ) from ⟨ht.1.le,ht.2.le⟩)
  obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc' (hc j).2 hcont.continuousOn hval
  change infiniteMartin D (x:ℂ)=t at hxt
  have hxcrit : c j<x := lt_of_le_of_ne hx.1 (by
    intro heq
    rw [←heq] at hxt
    exact ht.2.ne hxt.symm)
  have hxright : x<(enum j).right := lt_of_le_of_ne hx.2 (by
    intro heq
    rw [heq,hright] at hxt
    exact ht.1.ne' hxt.symm)
  refine ⟨x,⟨⟨hxcrit,hxright⟩,hxt⟩,?_⟩
  intro y hy
  exact (infiniteMartin_strictAnti_right_half_gap enum D labels ha hb hG hE hmin hU hk hk1
    hden hs hc hroot hTheta hconv hinj j).injOn ⟨hy.1.1.le,hy.1.2.le⟩ hx (hy.2.trans hxt.symm)

#print axioms infiniteMartin_strictMono_left_half_gap
#print axioms infiniteMartin_strictAnti_right_half_gap
#print axioms exists_unique_left_slit_preimage
#print axioms exists_unique_right_slit_preimage

end Cantor.InverseSpectral.Realization.Boundary
