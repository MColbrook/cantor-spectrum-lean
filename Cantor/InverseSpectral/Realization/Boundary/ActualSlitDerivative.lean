module

public import Cantor.InverseSpectral.Realization.Boundary.SlitBoundaryHopf
public import Cantor.InverseSpectral.Comb.Domain
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual nonzero derivatives on an open side of a comb slit

At a real preimage strictly below the tip, continuity confines the map
below the tip nearby. The actual comb image excludes the slit line in
the upper half-plane. The proved Hopf lemma therefore yields a nonzero
derivative. Boundary monotonicity fixes its exact vertical orientation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Metric
open scoped Topology

theorem deriv_ne_zero_at_actual_comb_slit {J : Type*} (Pi : Comb.Data J) (j : J)
    {P F : ℂ→ℂ} {a b p : ℝ}
    (hP : AnalyticOnNhd ℂ P {z : ℂ|z.re∈Ioo a b})
    (hmatch : EqOn P F ({z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet))
    (hmaps : MapsTo F upperHalfPlaneSet Pi.domain) (hp : p∈Ioo a b)
    (hre : (P (p:ℂ)).re=Pi.position j) (hheight : (P (p:ℂ)).im<Pi.height j) :
    deriv P (p:ℂ)≠0 := by
  have hpU : (p:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by simpa using! hp
  have hPc := (hP (p:ℂ) hpU).continuousAt
  have hnhds : {z : ℂ|z.re∈Ioo a b}∩{z : ℂ|(P z).im<Pi.height j}∈𝓝 (p:ℂ) :=
    inter_mem ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hpU)
      ((Complex.continuous_im.continuousAt.comp hPc).eventually (gt_mem_nhds hheight))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  apply deriv_ne_zero_of_re_avoids_vertical_line hR (hP.mono (fun z hz => (hball hz).1))
  intro z hz heq
  have hzm := hmatch ⟨(hball hz.1).1,hz.2⟩
  have hdomain := hmaps hz.2
  have hzre : (F z).re=Pi.position j := by rw [←hzm,heq,hre]
  have hzheight := hdomain.2.2 j hzre
  rw [←hzm] at hzheight
  exact (hball hz.1).2.not_ge hzheight.le

theorem re_deriv_eq_zero_of_vertical_trace {P : ℂ→ℂ} {a b p u : ℝ}
    (hP : AnalyticOnNhd ℂ P {z : ℂ|z.re∈Ioo a b})
    (hp : p∈Ioo a b) (hre : ∀x∈Ioo a b,(P (x:ℂ)).re=u) :
    (deriv P (p:ℂ)).re=0 := by
  have hpU : (p:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by simpa using! hp
  have hd := (hP (p:ℂ) hpU).differentiableAt.hasDerivAt.real_of_complex
  have hconst : HasDerivAt (fun x : ℝ => (P (x:ℂ)).re) 0 p := by
    apply (hasDerivAt_const p u).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact hre x hx
  exact hd.unique hconst

theorem exists_positive_vertical_derivative_of_monotone {P : ℂ→ℂ} {M : ℝ→ℝ}
    {a b p u : ℝ} {S : Set ℝ}
    (hP : AnalyticOnNhd ℂ P {z : ℂ|z.re∈Ioo a b})
    (hp : p∈Ioo a b) (hre : ∀x∈Ioo a b,(P (x:ℂ)).re=u)
    (him : ∀x∈Ioo a b,(P (x:ℂ)).im=M x)
    (hS : S∈𝓝 p) (hmono : MonotoneOn M S) (hne : deriv P (p:ℂ)≠0) :
    ∃d : ℝ,0<d ∧ HasDerivAt (fun x : ℝ => P (x:ℂ)) ((d:ℂ)*I) p := by
  have hpU : (p:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by simpa using! hp
  have hd := (hP (p:ℂ) hpU).differentiableAt.hasDerivAt
  have hdIm : HasDerivAt (fun x : ℝ => (P (x:ℂ)).im) (deriv P (p:ℂ)).im p := by
    simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hd.comp_ofReal
  have hdM : HasDerivAt M (deriv P (p:ℂ)).im p := by
    apply hdIm.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact (him x hx).symm
  have hnonneg : 0≤(deriv P (p:ℂ)).im := by
    have hn := hmono.derivWithin_nonneg (x:=p)
    rw [derivWithin_of_mem_nhds hS,hdM.deriv] at hn
    exact hn
  have hreal := re_deriv_eq_zero_of_vertical_trace hP hp hre
  have hpos : 0<(deriv P (p:ℂ)).im := lt_of_le_of_ne hnonneg (by
    intro heq
    apply hne
    exact Complex.ext (by simpa using! hreal) (by simpa using! heq.symm))
  refine ⟨(deriv P (p:ℂ)).im,hpos,?_⟩
  convert! hd.comp_ofReal using 1
  apply Complex.ext <;> simp [hreal]

theorem exists_negative_vertical_derivative_of_antitone {P : ℂ→ℂ} {M : ℝ→ℝ}
    {a b p u : ℝ} {S : Set ℝ}
    (hP : AnalyticOnNhd ℂ P {z : ℂ|z.re∈Ioo a b})
    (hp : p∈Ioo a b) (hre : ∀x∈Ioo a b,(P (x:ℂ)).re=u)
    (him : ∀x∈Ioo a b,(P (x:ℂ)).im=M x)
    (hS : S∈𝓝 p) (hmono : AntitoneOn M S) (hne : deriv P (p:ℂ)≠0) :
    ∃d : ℝ,0<d ∧ HasDerivAt (fun x : ℝ => P (x:ℂ)) ((d:ℂ)*(-I)) p := by
  have hpU : (p:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by simpa using! hp
  have hd := (hP (p:ℂ) hpU).differentiableAt.hasDerivAt
  have hdIm : HasDerivAt (fun x : ℝ => (P (x:ℂ)).im) (deriv P (p:ℂ)).im p := by
    simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hd.comp_ofReal
  have hdM : HasDerivAt M (deriv P (p:ℂ)).im p := by
    apply hdIm.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    exact (him x hx).symm
  have hnonpos : (deriv P (p:ℂ)).im≤0 := by
    have hn := hmono.derivWithin_nonpos (x:=p)
    rw [derivWithin_of_mem_nhds hS,hdM.deriv] at hn
    exact hn
  have hreal := re_deriv_eq_zero_of_vertical_trace hP hp hre
  have hneg : (deriv P (p:ℂ)).im<0 := lt_of_le_of_ne hnonpos (by
    intro heq
    apply hne
    exact Complex.ext (by simpa using! hreal) (by simpa using! heq))
  refine ⟨-(deriv P (p:ℂ)).im,neg_pos.mpr hneg,?_⟩
  convert! hd.comp_ofReal using 1
  apply Complex.ext <;> simp [hreal]

#print axioms deriv_ne_zero_at_actual_comb_slit
#print axioms re_deriv_eq_zero_of_vertical_trace
#print axioms exists_positive_vertical_derivative_of_monotone
#print axioms exists_negative_vertical_derivative_of_antitone

end Cantor.InverseSpectral.Realization.Boundary
