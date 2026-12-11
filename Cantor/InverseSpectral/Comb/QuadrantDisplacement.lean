module

public import Cantor.InverseSpectral.Comb.FiniteRootDisplacement
public import Cantor.Operators.CompactCauchyTail
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # A genuine quadrant minimum principle and finite Pick displacement

The bounded maximum principle on actual ball truncations propagates
nonnegative axis values and an actual nonnegative tail into the quadrant.
The compact Cauchy representation supplies the finite Pick tail.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Set Metric Bornology TauCeti InnerProductSpace
open scoped Topology

theorem nonneg_on_quadrant_of_axes_and_tail {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u {z : ℂ | 0 < z.re ∧ 0 < z.im})
    (hc : ContinuousOn u {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im})
    (hreal : ∀ t : ℝ, 0 ≤ t → 0 ≤ u (t : ℂ))
    (himag : ∀ t : ℝ, 0 ≤ t → 0 ≤ u ((t : ℂ) * I))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in
      cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re ∧ 0 < z.im}, -ε ≤ u z) :
    ∀ z : ℂ, 0 < z.re → 0 < z.im → 0 ≤ u z := by
  intro z hzr hzi
  by_contra hn
  have hzneg : u z < 0 := lt_of_not_ge hn
  let ε : ℝ := -u z / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ht := htail ε hε
  rw [eventually_inf_principal] at ht
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp ht
  let S : ℝ := max R (‖z‖+1)
  let Q : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im}
  let C : Set ℂ := {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im}
  let Ω : Set ℂ := Q ∩ ball 0 S
  have hQ : IsOpen Q := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hC : IsClosed C := (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)
  have hΩ : IsOpen Ω := hQ.inter isOpen_ball
  have hΩb : IsBounded Ω := isBounded_ball.subset inter_subset_right
  have hΩC : closure Ω ⊆ C := closure_minimal (fun w hw => ⟨hw.1.1.le,hw.1.2.le⟩) hC
  have hz : z ∈ Ω := ⟨⟨hzr,hzi⟩,by
    rw [mem_ball,dist_zero_right]
    exact lt_of_lt_of_le (by linarith : ‖z‖ < ‖z‖+1) (le_max_right _ _)⟩
  have hb : ∀ w ∈ frontier Ω, -u w ≤ ε := by
    intro w hw
    have hwC := hΩC (frontier_subset_closure hw)
    have hwout : w ∉ Ω := (hΩ.frontier_eq.subset hw).2
    by_cases hwQ : w ∈ Q
    · have hnorm : S ≤ ‖w‖ := by
        by_contra! hlt
        exact hwout ⟨hwQ,by simpa only [mem_ball,dist_zero_right] using hlt⟩
      have h := hR ((le_max_left R (‖z‖+1)).trans hnorm) hwQ
      linarith
    · have hzero : w.re = 0 ∨ w.im = 0 := by
        change ¬(0 < w.re ∧ 0 < w.im) at hwQ
        change 0 ≤ w.re ∧ 0 ≤ w.im at hwC
        rcases eq_or_lt_of_le hwC.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm (le_of_not_gt (fun hi => hwQ ⟨h,hi⟩)) hwC.2)
      have hnonneg : 0 ≤ u w := by
        rcases hzero with hr | hi
        · have heq : w = (w.im : ℂ)*I := by apply Complex.ext <;> simp [hr]
          rw [heq]
          exact himag w.im hwC.2
        · have heq : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
          rw [heq]
          exact hreal w.re hwC.1
      linarith
  have hbound : -u z ≤ ε :=
    (hu.neg.mono inter_subset_left).subharmonicOn.le_of_le_frontier hΩ hΩb
      (hc.neg.mono hΩC) (harmonicOnNhd_const ε) continuousOn_const hb z (subset_closure hz)
  dsimp only [ε] at hbound
  linarith

#print axioms nonneg_on_quadrant_of_axes_and_tail

end Cantor.InverseSpectral.Comb

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set Bornology TauCeti UpperHalfPlane InnerProductSpace
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_re_displacement_lower {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j)) ≤ G)
    {w : ℂ} (hre : 0 ≤ w.re) (him : 0 < w.im) :
    w.re-Real.sqrt G ≤ (D.finitePickLift w).re := by
  by_cases hr0 : w.re = 0
  · have heq : w = (w.im : ℂ)*I := by apply Complex.ext <;> simp [hr0]
    rw [heq,D.finitePickLift_imaginary_re_zero]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
      Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero]
    linarith [Real.sqrt_nonneg G]
  have hr : 0 < w.re := lt_of_le_of_ne hre (Ne.symm hr0)
  let u : ℂ → ℝ := fun z => (D.finitePickLift z).re-z.re+Real.sqrt G
  have hu : HarmonicOnNhd u {z : ℂ | 0 < z.re ∧ 0 < z.im} := by
    intro z hz
    have hF := (D.differentiableOn_finitePickLift.analyticOnNhd
      isOpen_upperHalfPlaneSet z hz.2).harmonicAt_re
    exact (hF.sub analyticAt_id.harmonicAt_re).add (harmonicAt_const _)
  have hc : ContinuousOn u {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} :=
    ((Complex.continuous_re.comp_continuousOn D.continuousOn_finitePickLift_closed).sub
      Complex.continuous_re.continuousOn).add continuousOn_const |>.mono (fun _ hz => hz.2)
  have hreal (t : ℝ) (ht : 0 ≤ t) : 0 ≤ u (t : ℂ) := by
    have h := D.finitePickLift_real_displacement_lower hG ht
    dsimp only [u]
    simp only [Complex.ofReal_re]
    linarith
  have himag (t : ℝ) (ht : 0 ≤ t) : 0 ≤ u ((t : ℂ)*I) := by
    dsimp only [u]
    rw [D.finitePickLift_imaginary_re_zero]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
      Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero,zero_sub,zero_add]
    exact Real.sqrt_nonneg G
  have htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in
      cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re ∧ 0 < z.im}, -ε ≤ u z := by
    intro ε hε
    have hl := (Complex.continuous_re.tendsto 0).comp D.tendsto_finitePickLift_sub_id_cobounded
    have hsmall : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
        -ε < (D.finitePickLift z-z).re :=
      (tendsto_order.mp hl).1 _ (by simpa using neg_neg_of_pos hε)
    have hmono : cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re ∧ 0 < z.im} ≤
        cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet :=
      inf_le_inf_left _ (Filter.principal_mono.mpr (fun _ hz => hz.2))
    filter_upwards [hmono hsmall] with z hz
    dsimp only [u]
    simp only [Complex.sub_re] at hz
    linarith [Real.sqrt_nonneg G]
  have h := Comb.nonneg_on_quadrant_of_axes_and_tail hu hc hreal himag htail w hr him
  dsimp only [u] at h
  linarith

#print axioms finitePickLift_re_displacement_lower

end Cantor.InverseSpectral.Realization.FiniteGapData
