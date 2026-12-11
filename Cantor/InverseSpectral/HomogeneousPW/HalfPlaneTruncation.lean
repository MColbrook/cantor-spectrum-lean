module

public import Cantor.InverseSpectral.HomogeneousPW.PerronBudget

/-! # A genuine continuous subsolution across real gaps

For a continuous function harmonic on both open half-planes and zero at
the real points of an open domain, its positive part above a strictly
positive threshold is subharmonic throughout that domain. Near each
real domain point the truncation is literally zero. Thus no unproved
reflection or boundary differentiability statement is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology

theorem halfplane_truncation_subharmonic {H : ℂ→ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hH : Continuous H)
    (hupper : HarmonicOnNhd H {z : ℂ | 0<z.im})
    (hlower : HarmonicOnNhd H {z : ℂ | z.im<0})
    (hreal : ∀z∈Ω,z.im=0 → H z=0) {ε : ℝ} (hε : 0<ε) :
    SubharmonicOn (fun z=>max (H z-ε) 0) Ω := by
  have hU : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hL : IsOpen {z : ℂ | z.im<0} := isOpen_lt Complex.continuous_im continuous_const
  have hsub {V : Set ℂ} (hV : IsOpen V) (hh : HarmonicOnNhd H V) :
      SubharmonicOn (fun z=>max (H z-ε) 0) V := by
    simpa only [Pi.sup_apply,Pi.sub_apply] using!
      ((hh.sub (harmonicOnNhd_const ε)).subharmonicOn.sup
        (harmonicOnNhd_const 0).subharmonicOn hV)
  apply subharmonicOn_of_locally_subharmonicOn
  intro z hz
  rcases lt_trichotomy 0 z.im with him|him|him
  · exact ⟨{w : ℂ | 0<w.im},hU,him,(hsub hU hupper).mono inter_subset_right⟩
  · let V : Set ℂ := {w | H w<ε}
    have hV : IsOpen V := isOpen_lt hH continuous_const
    have hzV : z∈V := by change H z<ε; rw [hreal z hz him.symm]; exact hε
    refine ⟨V,hV,hzV,?_⟩
    have hzero : SubharmonicOn (fun _ : ℂ=>(0:ℝ)) (Ω∩V) := (harmonicOnNhd_const 0).subharmonicOn
    apply hzero.congr (hΩ.inter hV)
    intro w hw
    exact max_eq_right (sub_nonpos.mpr hw.2.le)
  · exact ⟨{w : ℂ | w.im<0},hL,him,(hsub hL hlower).mono inter_subset_right⟩

theorem truncation_le_perron_indicator {H : ℂ→ℝ} {Ω A : Set ℂ}
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hH : Continuous H)
    (hupper : HarmonicOnNhd H {z : ℂ | 0<z.im})
    (hlower : HarmonicOnNhd H {z : ℂ | z.im<0})
    (hreal : ∀z∈Ω,z.im=0 → H z=0) {ε : ℝ} (hε : 0<ε)
    (hfront : ∀z∈frontier Ω,max (H z-ε) 0≤A.indicator (fun _=>(1:ℝ)) z)
    {z : ℂ} (hz : z∈closure Ω) :
    max (H z-ε) 0≤perronSolution Ω (A.indicator (fun _=>1)) z := by
  have hgb : BddAbove ((A.indicator (fun _=>(1:ℝ))) '' frontier Ω) := by
    classical
    refine ⟨1,?_⟩
    rintro y ⟨w,hw,rfl⟩
    change A.indicator (fun _=>(1:ℝ)) w≤1
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  apply le_perronSolution hΩ hb hgb ?_ hz
  rw [mem_perronFamily]
  exact ⟨halfplane_truncation_subharmonic hΩ hH hupper hlower hreal hε,
    ((hH.sub continuous_const).max continuous_const).continuousOn,hfront⟩

#print axioms halfplane_truncation_subharmonic
#print axioms truncation_le_perron_indicator

end Cantor.InverseSpectral.HomogeneousPW
