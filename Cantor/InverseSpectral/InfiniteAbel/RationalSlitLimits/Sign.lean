module

public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.PhysicalRatio

/-! # Exact signed parity of the actual real Cauchy quotient

Both compactified node differences reverse orientation, so their ratio
has the physical sign (r-xψ)/(r-xθ). The strictly positive remaining
factor comes from the actual real Cauchy factorizations, including
removable reference zeros. The exponential form records the same parity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex

theorem real_div_norm_eq_one_of_pos {v : ℝ} (hv : 0<v) :
    (v:ℂ)/(‖(v:ℂ)‖:ℂ)=1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  exact div_self (Complex.ofReal_ne_zero.mpr hv.ne')

theorem real_div_norm_eq_neg_one_of_neg {v : ℝ} (hv : v<0) :
    (v:ℂ)/(‖(v:ℂ)‖:ℂ)= -1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hv,Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hv.ne]

theorem real_node_ratio_normalized_sign_exp {r x y B : ℝ}
    (hx : r≠x) (hy : r≠y) (hB : 0<B) :
    (((r-y)/(r-x)*B:ℝ):ℂ)/(‖(((r-y)/(r-x)*B:ℝ):ℂ)‖:ℂ)=
      Complex.exp ((Real.pi:ℂ)*I*((if y<r then (1:ℝ) else 0)-(if x<r then (1:ℝ) else 0))) := by
  by_cases hyr : y<r <;> by_cases hxr : x<r
  · have hv : 0<(r-y)/(r-x)*B := mul_pos (div_pos (sub_pos.mpr hyr) (sub_pos.mpr hxr)) hB
    rw [real_div_norm_eq_one_of_pos hv]
    simp [hyr,hxr]
  · have hxr' : r<x := lt_of_le_of_ne (le_of_not_gt hxr) hx
    have hv : (r-y)/(r-x)*B<0 := mul_neg_of_neg_of_pos
      (div_neg_of_pos_of_neg (sub_pos.mpr hyr) (sub_neg.mpr hxr')) hB
    rw [real_div_norm_eq_neg_one_of_neg hv]
    simp [hyr,hxr,Complex.exp_pi_mul_I]
  · have hyr' : r<y := lt_of_le_of_ne (le_of_not_gt hyr) hy
    have hv : (r-y)/(r-x)*B<0 := mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (sub_neg.mpr hyr') (sub_pos.mpr hxr)) hB
    rw [real_div_norm_eq_neg_one_of_neg hv]
    simp [hyr,hxr,Complex.exp_neg,Complex.exp_pi_mul_I]
  · have hxr' : r<x := lt_of_le_of_ne (le_of_not_gt hxr) hx
    have hyr' : r<y := lt_of_le_of_ne (le_of_not_gt hyr) hy
    have hv : 0<(r-y)/(r-x)*B := mul_pos (div_pos_of_neg_of_neg (sub_neg.mpr hyr') (sub_neg.mpr hxr')) hB
    rw [real_div_norm_eq_one_of_pos hv]
    simp [hyr,hxr]

#print axioms real_div_norm_eq_one_of_pos
#print axioms real_div_norm_eq_neg_one_of_neg
#print axioms real_node_ratio_normalized_sign_exp

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem physicalDivisorCauchyRatio_real_node_factorization
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nuTheta nuPsi : ProbabilityMeasure ℝ)
    (hsTheta : (nuTheta:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hsPsi : (nuPsi:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hpTheta : ∀z : ℂ,z.im≠0 → resolventTransform (nuTheta:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (hpPsi : ∀z : ℂ,z.im≠0 → resolventTransform (nuPsi:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (hrTheta : r≠gapNode (d.enumeration k).left (d.enumeration k).right (theta k)) :
    ∃B : ℝ,0<B ∧ physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ)=
      (((r-gapNode (d.enumeration k).left (d.enumeration k).right (psi k))/
        (r-gapNode (d.enumeration k).left (d.enumeration k).right (theta k))*B:ℝ):ℂ) := by
  obtain ⟨A,hA,hct⟩ := d.compact_divisor_cauchy_gap_factorization hE hmin hU hmu hgap
    theta nuTheta hsTheta hpTheta k hr
  obtain ⟨B,hB,hcp⟩ := d.compact_divisor_cauchy_gap_factorization hE hmin hU hmu hgap
    psi nuPsi hsPsi hpPsi k hr
  let x := gapNode (d.enumeration k).left (d.enumeration k).right (theta k)
  let y := gapNode (d.enumeration k).left (d.enumeration k).right (psi k)
  have hx0 : 0≤x := (hmin.2 (d.enumeration k).left_mem).trans
    (gapNode_mem_Icc (d.enumeration k).left_lt_right.le (theta k)).1
  have hy0 : 0≤y := (hmin.2 (d.enumeration k).left_mem).trans
    (gapNode_mem_Icc (d.enumeration k).left_lt_right.le (psi k)).1
  have hr0 : 0≤r := (hmin.2 (d.enumeration k).left_mem).trans hr.1.le
  have hx1 : x+1≠0 := by linarith
  have hy1 : y+1≠0 := by linarith
  have hr1 : r+1≠0 := by linarith
  refine ⟨((x+1)*B)/((y+1)*A),div_pos (mul_pos (by linarith) hB) (mul_pos (by linarith) hA),?_⟩
  have hqEq : ((r:ℂ)+1)⁻¹=(spectralCompactification r:ℂ) := by
    simp only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one]
  rw [physicalDivisorCauchyRatio,hqEq,hcp,hct,←Complex.ofReal_div]
  apply congrArg Complex.ofReal
  change (((r+1)⁻¹-(y+1)⁻¹)*B)/(((r+1)⁻¹-(x+1)⁻¹)*A)=
    (r-y)/(r-x)*(((x+1)*B)/((y+1)*A))
  field_simp [hx1,hy1,hr1,hA.ne',sub_ne_zero.mpr hrTheta]
  rw [show y+1-(r+1)= -(r-y) by ring,show x+1-(r+1)= -(r-x) by ring,neg_div_neg_eq]

#print axioms physicalDivisorCauchyRatio_real_node_factorization

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
