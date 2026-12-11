module

public import Cantor.InverseSpectral.EndpointProduct.Series
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The literal convergent infinite endpoint product

The countable product is the unconditional Mathlib `HasProd`/`tprod`, with
absolute summability of actual logarithmic gap increments proved from
summable physical gap widths. Its square-root channel is exactly the
normalized endpoint Krein function already identified with finite Weyl
limits.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.EndpointProduct

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization
open scoped BigOperators

def gapLogarithm (a b : ℝ) (z : ℂ) : ℂ := Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z)

theorem exp_gapLogarithm (a b : ℝ) {z : ℂ} (hz : 0<z.im) :
    Complex.exp (gapLogarithm a b z)=(z-(b:ℂ))/(z-(a:ℂ)) := by
  rw [gapLogarithm,Complex.exp_sub,Complex.exp_log (real_sub_complex_ne_zero hz.ne' b),
    Complex.exp_log (real_sub_complex_ne_zero hz.ne' a)]
  rw [show (b:ℂ)-z= -(z-(b:ℂ)) by ring,
    show (a:ℂ)-z= -(z-(a:ℂ)) by ring,neg_div_neg_eq]

theorem summable_gapLogarithm (a b : ℕ→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) {z : ℂ} (hz : 0<z.im) :
    Summable (fun j=>gapLogarithm (a j) (b j) z) := by
  have hr : Summable (fun j=>((realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j):ℝ):ℂ)) :=
    hs.of_norm_bounded (fun j=>by
      simpa only [Complex.norm_real] using realSubtractionPrimitive_width_bound (hab j))
  apply ((summable_intervalKreinLog a b hab hs hz).add hr).congr
  intro j
  rw [intervalKreinLog_eq_log (hab j) hz]
  rw [sub_add_cancel]
  rfl

theorem hasProd_endpoint_ratios (a b : ℕ→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) {z : ℂ} (hz : 0<z.im) :
    HasProd (fun j=>(z-(b j:ℂ))/(z-(a j:ℂ)))
      (Complex.exp (∑'j,gapLogarithm (a j) (b j) z)) := by
  have h := (summable_gapLogarithm a b hab hs hz).hasSum.cexp
  have he : (Complex.exp ∘ (fun j=>gapLogarithm (a j) (b j) z))=
      (fun j=>(z-(b j:ℂ))/(z-(a j:ℂ))) :=
    funext (fun j=>exp_gapLogarithm (a j) (b j) hz)
  rw [he] at h
  exact h

theorem infinite_phase_log_normalization (a b : ℕ→ℝ) (ha0 : ∀j,0≤a j)
    (hab : ∀j,a j≤b j)
    (hdisj : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hs : Summable (fun j=>b j-a j)) {z : ℂ} (hz : 0<z.im) :
    2*(((-(∑'j,(realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j)))/2:ℝ):ℂ)+
      kreinLogarithm (phaseMeasure (endpointPhase a b)) z)=
      -Complex.log (-z)-∑'j,gapLogarithm (a j) (b j) z := by
  have hi := summable_intervalKreinLog a b hab hs hz
  have hr : Summable (fun j=>((realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j):ℝ):ℂ)) :=
    hs.of_norm_bounded (fun j=>by
      simpa only [Complex.norm_real] using realSubtractionPrimitive_width_bound (hab j))
  have hsum : (∑'j,gapLogarithm (a j) (b j) z)=
      (∑'j,intervalKreinLog (a j) (b j) z)+
        (((∑'j,(realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j))):ℝ):ℂ) := by
    rw [Complex.ofReal_tsum,←hi.tsum_add hr]
    apply tsum_congr
    intro j
    rw [intervalKreinLog_eq_log (hab j) hz]
    simp only [gapLogarithm,sub_add_cancel]
  rw [endpoint_log_eq_gap_sum a b ha0 hdisj hz,halfLineKreinLog_eq_neg_log hz,hsum]
  push_cast
  ring

theorem infiniteGreenValue_square_product_identity (a b : ℕ→ℝ) (ha0 : ∀j,0≤a j)
    (hab : ∀j,a j≤b j)
    (hdisj : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hs : Summable (fun j=>b j-a j)) {z : ℂ} (hz : 0<z.im) :
    4*(infiniteGreenValue a b z)^2*(z*∏'j,(z-(b j:ℂ))/(z-(a j:ℂ)))= -1 := by
  let A := ((-(∑'j,(realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j)))/2:ℝ):ℂ)
  let L := kreinLogarithm (phaseMeasure (endpointPhase a b)) z
  let S := ∑'j,gapLogarithm (a j) (b j) z
  have hg : infiniteGreenValue a b z=Complex.exp (A+L)/2 := by
    simp only [infiniteGreenValue,infiniteNormalization,Complex.ofReal_div,
      Complex.ofReal_exp,Complex.ofReal_ofNat,kreinFunction,Complex.exp_add,A,L]
    ring
  have hp : (Complex.exp (A+L))^2=Complex.exp (2*(A+L)) := by
    rw [pow_two,←Complex.exp_add]
    congr 1
    ring
  have hnorm : 2*(A+L)= -Complex.log (-z)-S :=
    infinite_phase_log_normalization a b ha0 hab hdisj hs hz
  have hpow : 4*(infiniteGreenValue a b z)^2=Complex.exp (-Complex.log (-z)-S) := by
    rw [hg]
    calc
      4*(Complex.exp (A+L)/2)^2=(Complex.exp (A+L))^2 := by ring
      _ = _ := hp.trans (congrArg Complex.exp hnorm)
  rw [hpow,(hasProd_endpoint_ratios a b hab hs hz).tprod_eq]
  change Complex.exp (-Complex.log (-z)-S)*(z*Complex.exp S)= -1
  have hzne : z≠0 := by intro h;simpa [h] using hz
  rw [Complex.exp_sub,Complex.exp_neg,Complex.exp_log (neg_ne_zero.mpr hzne)]
  field_simp [Complex.exp_ne_zero,hzne]

theorem infiniteWeylValue_sq (a b : ℕ→ℝ) (ha0 : ∀j,0≤a j) (hab : ∀j,a j≤b j)
    (hdisj : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hs : Summable (fun j=>b j-a j)) {z : ℂ} (hz : 0<z.im) :
    (infiniteWeylValue a b z)^2= -z*∏'j,(z-(b j:ℂ))/(z-(a j:ℂ)) := by
  have h := infiniteGreenValue_square_product_identity a b ha0 hab hdisj hs hz
  rw [infiniteWeylValue]
  field_simp [infiniteGreenValue_ne_zero a b z]
  linear_combination h

#print axioms summable_gapLogarithm
#print axioms hasProd_endpoint_ratios
#print axioms infiniteGreenValue_square_product_identity
#print axioms infiniteWeylValue_sq

end Cantor.InverseSpectral.EndpointProduct
