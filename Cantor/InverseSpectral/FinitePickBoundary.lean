module

public import Cantor.InverseSpectral.FinitePickDerivative
public import TauCeti.Analysis.Complex.Pick.Boundary
public import Mathlib.MeasureTheory.Measure.Support

/-! # The finite Pick lift is real on the two exterior boundary rays -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane MeasureTheory
open scoped BigOperators Topology ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

def pickSupportRadius : ℝ := 1+∑j : Fin N, D.right j

theorem pickSupportRadius_pos : 0<D.pickSupportRadius := by
  have hs : 0≤∑j : Fin N, D.right j :=
    Finset.sum_nonneg (fun j _ => ((D.left_pos j).trans (D.width_pos j)).le)
  dsimp only [pickSupportRadius]
  linarith

theorem right_lt_pickSupportRadius_sq (j : Fin N) : D.right j<D.pickSupportRadius^2 := by
  have hs : 0≤∑j : Fin N, D.right j :=
    Finset.sum_nonneg (fun j _ => ((D.left_pos j).trans (D.width_pos j)).le)
  have hj : D.right j≤∑k : Fin N, D.right k := Finset.single_le_sum
    (fun k _ => ((D.left_pos k).trans (D.width_pos k)).le) (Finset.mem_univ j)
  dsimp only [pickSupportRadius]
  nlinarith

theorem finitePickLift_real_exterior {x : ℝ} (hx : D.pickSupportRadius≤|x|) :
    (D.finitePickLift (x:ℂ)).im=0 := by
  have hband (t : ℝ) (ht : t^2=x^2) : ∀j : Fin N, t^2∉Ioo (D.left j) (D.right j) := by
    intro j hj
    have hsq : D.pickSupportRadius^2≤x^2 := by
      have hR := D.pickSupportRadius_pos
      nlinarith [sq_abs x]
    rw [ht] at hj
    linarith [D.right_lt_pickSupportRadius_sq j,hj.2]
  have hreal (t : ℝ) (ht : t^2=x^2) : (D.finiteQuasimomentumExtension ((t:ℂ)^2)).im=0 := by
    rw [←Complex.ofReal_pow,D.finiteQuasimomentumExtension_ofReal]
    obtain ⟨r,hr,hval⟩ := D.finiteBoundary_band_value (sq_nonneg t) (hband t ht)
    simp [hval]
  by_cases hx0 : 0≤x
  · rw [D.finitePickLift_of_re_nonneg (by simpa using hx0)]
    exact hreal x rfl
  · rw [D.finitePickLift_of_re_neg (by simpa using lt_of_not_ge hx0)]
    simpa only [Complex.conj_ofReal,←Complex.ofReal_neg,Complex.neg_im,Complex.conj_im,neg_neg]
      using hreal (-x) (by ring)

theorem continuousOn_finitePickLift_positive_rectangle {a b d : ℝ} (ha : 0<a) :
    ContinuousOn D.finitePickLift (Icc a b ×ℂ Icc 0 d) := by
  have hmap : MapsTo (fun z : ℂ => z^2) (Icc a b ×ℂ Icc 0 d) {z : ℂ | 0≤z.im} := by
    intro z hz
    have hre : 0≤z.re := ha.le.trans hz.1.1
    change 0≤(z^2).im
    simp only [pow_two,Complex.mul_im]
    exact add_nonneg (mul_nonneg hre hz.2.1) (mul_nonneg hz.2.1 hre)
  apply (D.continuousOn_finiteQuasimomentumExtension.comp (continuous_pow 2).continuousOn hmap).congr
  intro z hz
  exact D.finitePickLift_of_re_nonneg (ha.le.trans hz.1.1)

theorem continuousOn_finitePickLift_negative_rectangle {a b d : ℝ} (hb : b<0) :
    ContinuousOn D.finitePickLift (Icc a b ×ℂ Icc 0 d) := by
  have hmap : MapsTo (fun z : ℂ => (-conj z)^2) (Icc a b ×ℂ Icc 0 d) {z : ℂ | 0≤z.im} := by
    intro z hz
    have hre : 0≤(-conj z).re := by simp only [Complex.neg_re,Complex.conj_re];linarith [hz.1.2]
    have him : 0≤(-conj z).im := by simpa using hz.2.1
    change 0≤((-conj z)^2).im
    simp only [pow_two,Complex.mul_im]
    exact add_nonneg (mul_nonneg hre him) (mul_nonneg him hre)
  have hc : Continuous (fun z : ℂ => (-conj z)^2) := by fun_prop
  apply ((D.continuousOn_finiteQuasimomentumExtension.comp hc.continuousOn hmap).conj.neg).congr
  intro z hz
  exact D.finitePickLift_of_re_neg (by linarith [hz.1.2])

theorem finitePickMeasure_Icc_zero {rho : Measure ℝ} [IsFiniteMeasure rho] {beta c : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(beta:ℂ)*z+∫x, nevanlinnaKernel z x ∂rho+(c:ℂ))
    {a b : ℝ} (hab : a<b)
    (hout : D.pickSupportRadius≤a ∨ b≤ -D.pickSupportRadius) : rho (Icc a b)=0 := by
  apply measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep hab (by norm_num : (0:ℝ)<1)
  · rcases hout with h | h
    · exact (D.continuousOn_finitePickLift_positive_rectangle (D.pickSupportRadius_pos.trans_le h)).im
    · exact (D.continuousOn_finitePickLift_negative_rectangle (h.trans_lt (neg_neg_of_pos D.pickSupportRadius_pos))).im
  · intro x hx
    apply D.finitePickLift_real_exterior
    rcases hout with h | h
    · exact h.trans (hx.1.trans (le_abs_self x))
    · have hneg : x≤ -D.pickSupportRadius := hx.2.trans h
      rw [abs_of_nonpos (by linarith [D.pickSupportRadius_pos] : x≤0)]
      linarith

#print axioms pickSupportRadius_pos
#print axioms right_lt_pickSupportRadius_sq
#print axioms finitePickLift_real_exterior
#print axioms continuousOn_finitePickLift_positive_rectangle
#print axioms continuousOn_finitePickLift_negative_rectangle
#print axioms finitePickMeasure_Icc_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
