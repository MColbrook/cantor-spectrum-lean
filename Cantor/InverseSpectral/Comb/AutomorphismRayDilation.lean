module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.Conformal.ExtremalFamily
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-! # Half-plane automorphisms fixing two ends along actual sequences

Two interior sequences suffice to identify the boundary fixed points of
the canonical disc-automorphism formula. No boundary extension of the
given automorphism is assumed. The classification and Cayley identities
are reused from the canonical Tau Ceti sources, Apache-2.0.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology ComplexConjugate

theorem exists_positive_dilation_of_automorphism_end_sequences {P : ℂ → ℂ}
    (hPd : DifferentiableOn ℂ P upperHalfPlaneSet)
    (hPb : BijOn P upperHalfPlaneSet upperHalfPlaneSet)
    {a b : ℕ → ℂ} (haH : ∀n, a n ∈ upperHalfPlaneSet)
    (hbH : ∀n, b n ∈ upperHalfPlaneSet)
    (ha : Tendsto a atTop (𝓝 0)) (hPa : Tendsto (P ∘ a) atTop (𝓝 0))
    (hb : Tendsto b atTop (cobounded ℂ))
    (hPbInf : Tendsto (P ∘ b) atTop (cobounded ℂ)) :
    ∃l : ℝ, 0 < l ∧ EqOn P (fun z => z * (l : ℂ)) upperHalfPlaneSet := by
  let C : ℂ → ℂ := fun z => (z - I) / (z + I)
  let K : ℂ → ℂ := fun w => I * (1 + w) / (1 - w)
  have hCb : BijOn C upperHalfPlaneSet (ball 0 1) :=
    bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hKb : BijOn K (ball 0 1) upperHalfPlaneSet :=
    bijOn_I_mul_one_add_div_one_sub_ball
  have hKC : ∀z ∈ upperHalfPlaneSet, K (C z) = z := by
    intro z hz
    exact I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hz.le)
  have hCK : ∀w ∈ ball (0 : ℂ) 1, C (K w) = w := by
    intro w hw
    exact sub_I_div_add_I_I_mul_one_add_div_one_sub (ne_of_mem_of_not_mem hw (by simp))
  have hCd : DifferentiableOn ℂ C upperHalfPlaneSet :=
    differentiableOn_sub_I_div_add_I.mono (fun z hz => add_I_ne_zero_of_im_nonneg hz.le)
  have hKd : DifferentiableOn ℂ K (ball 0 1) := by
    intro w hw
    exact (hasDerivAt_I_mul_one_add_div_one_sub
      (ne_of_mem_of_not_mem hw (by simp))).differentiableAt.differentiableWithinAt
  let Q := invFunOn P upperHalfPlaneSet
  have hQd : DifferentiableOn ℂ Q upperHalfPlaneSet := by
    simpa only [Q, hPb.image_eq] using hPd.invFunOn isOpen_upperHalfPlaneSet hPb.injOn
  have hQb : BijOn Q upperHalfPlaneSet upperHalfPlaneSet := hPb.symm hPb.invOn_invFunOn.symm
  let f := C ∘ P ∘ K
  let g := C ∘ Q ∘ K
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    hCd.comp (hPd.comp hKd hKb.mapsTo) (hPb.mapsTo.comp hKb.mapsTo)
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hCd.comp (hQd.comp hKd hKb.mapsTo) (hQb.mapsTo.comp hKb.mapsTo)
  have hfb : BijOn f (ball 0 1) (ball 0 1) := hCb.comp (hPb.comp hKb)
  have hgb : BijOn g (ball 0 1) (ball 0 1) := hCb.comp (hQb.comp hKb)
  have hgf : LeftInvOn g f (ball 0 1) := by
    intro w hw
    dsimp only [g, f, Q, Function.comp_apply]
    rw [hKC _ (hPb.mapsTo (hKb.mapsTo hw)),
      hPb.invOn_invFunOn.1 (hKb.mapsTo hw), hCK _ hw]
  have hfg : RightInvOn g f (ball 0 1) := by
    intro w hw
    dsimp only [g, f, Q, Function.comp_apply]
    rw [hKC _ (hQb.mapsTo (hKb.mapsTo hw)),
      hPb.invOn_invFunOn.2 (hKb.mapsTo hw), hCK _ hw]
  obtain ⟨u, c, _, hformula⟩ :=
    exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hfd hgd hfb.mapsTo hgb.mapsTo hgf hfg
  let M : ℂ → ℂ := fun w => (u : ℂ) * ((w - c) / (1 - conj (c : ℂ) * w))
  have hfM : EqOn f M (ball 0 1) := by
    intro w hw
    have h := hformula (Complex.UnitDisc.mk w (by simpa using hw))
    simpa only [coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] using h
  have hC0 : ContinuousAt C 0 := continuousAt_sub_I_div_add_I 0
  have hCzero : C 0 = -1 := by simp [C]
  have hCinf : Tendsto C (cobounded ℂ) (𝓝 1) := tendsto_sub_I_div_add_I_cobounded
  have hMfix (z : ℕ → ℂ) (hzH : ∀n, z n ∈ upperHalfPlaneSet) (v : ℂ)
      (hv : ‖v‖ ≤ 1) (hz : Tendsto (C ∘ z) atTop (𝓝 v))
      (hPz : Tendsto (C ∘ P ∘ z) atTop (𝓝 v)) : M v = v := by
    have hMc : ContinuousAt M v :=
      continuousAt_unitDiscStandardAutomorphismFormula (u : ℂ) c.norm_lt_one hv
    have heq : (M ∘ C ∘ z) = (C ∘ P ∘ z) := by
      funext n
      have h := hfM (hCb.mapsTo (hzH n))
      simpa only [f, Function.comp_apply, hKC _ (hzH n)] using h.symm
    exact tendsto_nhds_unique ((hMc.tendsto.comp hz).congr (congrFun heq)) hPz
  have hfix0 : M (-1) = -1 := hMfix a haH (-1) (by simp)
    (by simpa only [Function.comp_def, hCzero] using hC0.tendsto.comp ha)
    (by simpa only [Function.comp_def, hCzero] using hC0.tendsto.comp hPa)
  have hfixInf : M 1 = 1 := hMfix b hbH 1 (by simp)
    (hCinf.comp hb) (hCinf.comp hPbInf)
  have hMlim (v : ℂ) (hv : ‖v‖ ≤ 1) (hfix : M v = v) :
      Tendsto f (𝓝[ball 0 1] v) (𝓝 v) := by
    have hc : ContinuousAt M v :=
      continuousAt_unitDiscStandardAutomorphismFormula (u : ℂ) c.norm_lt_one hv
    have hm : Tendsto M (𝓝[ball 0 1] v) (𝓝 v) := by
      simpa only [hfix] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hm.congr' (eventually_nhdsWithin_of_forall (fun w hw => (hfM hw).symm))
  obtain ⟨hu, hc⟩ := coe_eq_one_and_conj_eq_of_tendsto hfM
    (hMlim 1 (by simp) hfixInf) (hMlim (-1) (by simp) hfix0)
  let r : ℝ := (c : ℂ).re
  have hreal : (r : ℂ) = c := conj_eq_iff_re.mp hc
  have hr : -1 < r ∧ r < 1 := abs_lt.mp ((abs_re_le_norm (c : ℂ)).trans_lt c.norm_lt_one)
  let l : ℝ := (1 - r) / (1 + r)
  have hl : 0 < l := div_pos (by linarith [hr.2]) (by linarith [hr.1])
  refine ⟨l, hl, ?_⟩
  intro z hz
  have h := hfM (hCb.mapsTo hz)
  dsimp only [f, M, Function.comp_apply] at h
  rw [hKC _ hz, hu, one_mul, ←hreal, conj_ofReal] at h
  have hid := sub_ofReal_div_one_sub_ofReal_mul_sub_I_div_add_I hz hr.1 hr.2
  have hzl : z * (l : ℂ) ∈ upperHalfPlaneSet := by
    change 0 < (z * (l : ℂ)).im
    simpa only [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add] using mul_pos hz hl
  exact hCb.injOn (hPb.mapsTo hz) hzl (h.trans hid)

#print axioms exists_positive_dilation_of_automorphism_end_sequences

end Cantor.InverseSpectral.Comb
