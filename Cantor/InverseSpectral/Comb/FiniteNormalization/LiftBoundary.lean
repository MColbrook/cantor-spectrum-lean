module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.SquareLift
public import TauCeti.Analysis.Complex.Pick.Boundary

/-! # The real exterior rays of the constructed Pick lift

The rectangle and inversion argument generalizes `FinitePickBoundary`;
its exterior threshold is obtained from the finite comb itself.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open scoped Topology ComplexConjugate

theorem continuousOn_squarePickLift_positive_rectangle {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im}) {a b d : ℝ} (ha : 0 < a) :
    ContinuousOn (squarePickLift F) (Icc a b ×ℂ Icc 0 d) := by
  have hmap : MapsTo (fun z : ℂ => z^2) (Icc a b ×ℂ Icc 0 d) {z | 0 ≤ z.im} := by
    intro z hz
    have hre : 0 ≤ z.re := ha.le.trans hz.1.1
    change 0 ≤ (z^2).im
    simp only [pow_two,Complex.mul_im]
    exact add_nonneg (mul_nonneg hre hz.2.1) (mul_nonneg hz.2.1 hre)
  apply (hFc.comp (continuous_pow 2).continuousOn hmap).congr
  intro z hz
  exact squarePickLift_of_re_nonneg F (ha.le.trans hz.1.1)

theorem continuousOn_squarePickLift_negative_rectangle {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im}) {a b d : ℝ} (hb : b < 0) :
    ContinuousOn (squarePickLift F) (Icc a b ×ℂ Icc 0 d) := by
  have hmap : MapsTo (fun z : ℂ => (-conj z)^2) (Icc a b ×ℂ Icc 0 d) {z | 0 ≤ z.im} := by
    intro z hz
    have hre : 0 ≤ (-conj z).re := by
      simp only [Complex.neg_re,Complex.conj_re]
      linarith [hz.1.2]
    have him : 0 ≤ (-conj z).im := by simpa using hz.2.1
    change 0 ≤ ((-conj z)^2).im
    simp only [pow_two,Complex.mul_im]
    exact add_nonneg (mul_nonneg hre him) (mul_nonneg him hre)
  have hc : Continuous (fun z : ℂ => (-conj z)^2) := by fun_prop
  apply ((hFc.comp hc.continuousOn hmap).conj.neg).congr
  intro z hz
  exact squarePickLift_of_re_neg F (by linarith [hz.1.2])

theorem squarePickLift_real_exterior {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (htail : ∀ t : ℝ, R ≤ t → (F (t:ℂ)).im = 0)
    {x : ℝ} (hx : R+1 ≤ |x|) : (squarePickLift F (x:ℂ)).im = 0 := by
  have hsq : R ≤ x^2 := by nlinarith [sq_abs x]
  have hreal (t : ℝ) (ht : t^2 = x^2) : (F ((t:ℂ)^2)).im = 0 := by
    rw [← Complex.ofReal_pow]
    exact htail _ (ht ▸ hsq)
  by_cases hx0 : 0 ≤ x
  · rw [squarePickLift_of_re_nonneg F (by simpa using hx0)]
    exact hreal x rfl
  · rw [squarePickLift_of_re_neg F (by simpa using lt_of_not_ge hx0)]
    simpa only [Complex.conj_ofReal,← Complex.ofReal_neg,Complex.neg_im,
      Complex.conj_im,neg_neg] using hreal (-x) (by ring)

theorem squarePickLift_measure_Icc_zero {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {beta c R : ℝ} (hR : 0 < R)
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (htail : ∀ t : ℝ, R ≤ t → (F (t:ℂ)).im = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (beta:ℂ)*z+∫ x, nevanlinnaKernel z x ∂rho+(c:ℂ))
    {a b : ℝ} (hab : a < b) (hout : R+1 ≤ a ∨ b ≤ -(R+1)) :
    rho (Icc a b) = 0 := by
  apply measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep hab zero_lt_one
  · rcases hout with h | h
    · exact (continuousOn_squarePickLift_positive_rectangle hFc (by linarith : 0 < a)).im
    · exact (continuousOn_squarePickLift_negative_rectangle hFc (by linarith : b < 0)).im
  · intro x hx
    apply squarePickLift_real_exterior hR htail
    rcases hout with h | h
    · exact h.trans (hx.1.trans (le_abs_self x))
    · rw [abs_of_nonpos (by linarith [hx.2] : x ≤ 0)]
      linarith [hx.2]

#print axioms continuousOn_squarePickLift_positive_rectangle
#print axioms continuousOn_squarePickLift_negative_rectangle
#print axioms squarePickLift_real_exterior
#print axioms squarePickLift_measure_Icc_zero

end Cantor.InverseSpectral.Comb
