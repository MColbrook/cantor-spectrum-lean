module

public import Cantor.InverseSpectral.EndpointProduct.Bounds
public import Cantor.InverseSpectral.EndpointProduct.Phase

/-! # The convergent infinite endpoint normalization and gap integrals

The approximation may expand each retained gap. Only convergence of each
endpoint and the corrected expansion/total-width inequalities are used;
no summable coordinatewise majorant of transformed gaps is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.EndpointProduct

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization
open scoped BigOperators

def infiniteNormalization (a b : ℕ→ℝ) : ℝ :=
  Real.exp (-(∑'j,(realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j)))/2)/2

theorem infiniteNormalization_pos (a b : ℕ→ℝ) : 0 < infiniteNormalization a b :=
  div_pos (Real.exp_pos _) (by norm_num)

def infiniteGreenValue (a b : ℕ→ℝ) (z : ℂ) : ℂ :=
  (infiniteNormalization a b:ℂ)*kreinFunction (phaseMeasure (endpointPhase a b)) z

def infiniteWeylValue (a b : ℕ→ℝ) (z : ℂ) : ℂ := -1/(2*infiniteGreenValue a b z)

theorem infiniteGreenValue_ne_zero (a b : ℕ→ℝ) (z : ℂ) : infiniteGreenValue a b z≠0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (infiniteNormalization_pos a b).ne') (Complex.exp_ne_zero _)

theorem tendsto_expanded_gap_integrals (a b : ℕ→ℝ) (aN bN : ℕ→ℕ→ℝ)
    (hab : ∀j,a j≤b j) (hN : ∀N j,aN N j≤bN N j)
    (hs : Summable (fun j=>b j-a j))
    (ha : ∀j,Tendsto (fun N=>aN N j) atTop (𝓝 (a j)))
    (hb : ∀j,Tendsto (fun N=>bN N j) atTop (𝓝 (b j)))
    (hexpand : ∀N j,j<N→b j-a j≤bN N j-aN N j)
    (htotal : ∀N,∑j∈Finset.range N,(bN N j-aN N j)≤∑'j,(b j-a j))
    {z : ℂ} (hz : 0<z.im) :
    Tendsto (fun N=>∑j∈Finset.range N,intervalKreinLog (aN N j) (bN N j) z)
      atTop (𝓝 (∑'j,intervalKreinLog (a j) (b j) z)) := by
  apply tendsto_finiteBandTrace
    (fun N j=>intervalKreinLog (aN N j) (bN N j) z)
    (fun j=>intervalKreinLog (a j) (b j) z)
    (gap:=fun j=>kernelBound z*(b j-a j))
    (bandGap:=fun N j=>kernelBound z*(bN N j-aN N j))
    (hs.mul_left (kernelBound z))
  · intro j
    exact intervalKreinLog_width_bound (hab j) hz
  · intro j
    exact tendsto_intervalKreinLog (hab j) (fun N=>hN N j) (ha j) (hb j) hz
  · intro N j hj
    exact intervalKreinLog_width_bound (hN N j) hz
  · intro N j hj
    exact mul_le_mul_of_nonneg_left (hexpand N j hj) (kernelBound_pos hz).le
  · intro N
    simpa only [←Finset.mul_sum,tsum_mul_left] using
      mul_le_mul_of_nonneg_left (htotal N) (kernelBound_pos hz).le

theorem tendsto_expanded_normalization_sum (a b : ℕ→ℝ) (aN bN : ℕ→ℕ→ℝ)
    (hab : ∀j,a j≤b j) (hN : ∀N j,aN N j≤bN N j)
    (hs : Summable (fun j=>b j-a j))
    (ha : ∀j,Tendsto (fun N=>aN N j) atTop (𝓝 (a j)))
    (hb : ∀j,Tendsto (fun N=>bN N j) atTop (𝓝 (b j)))
    (hexpand : ∀N j,j<N→b j-a j≤bN N j-aN N j)
    (htotal : ∀N,∑j∈Finset.range N,(bN N j-aN N j)≤∑'j,(b j-a j)) :
    Tendsto (fun N=>∑j∈Finset.range N,
      (realSubtractionPrimitive (bN N j)-realSubtractionPrimitive (aN N j)))
      atTop (𝓝 (∑'j,(realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j)))) := by
  apply tendsto_finiteBandTrace
    (fun N j=>realSubtractionPrimitive (bN N j)-realSubtractionPrimitive (aN N j))
    (fun j=>realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j))
    (gap:=fun j=>b j-a j)
    (bandGap:=fun N j=>bN N j-aN N j) hs
  · intro j
    exact realSubtractionPrimitive_width_bound (hab j)
  · intro j
    exact ((hasDerivAt_realSubtractionPrimitive _).continuousAt.tendsto.comp (hb j)).sub
      ((hasDerivAt_realSubtractionPrimitive _).continuousAt.tendsto.comp (ha j))
  · intro N j hj
    exact realSubtractionPrimitive_width_bound (hN N j)
  · exact hexpand
  · exact htotal

theorem tendsto_expanded_normalization (a b : ℕ→ℝ) (aN bN : ℕ→ℕ→ℝ)
    (hab : ∀j,a j≤b j) (hN : ∀N j,aN N j≤bN N j)
    (hs : Summable (fun j=>b j-a j))
    (ha : ∀j,Tendsto (fun N=>aN N j) atTop (𝓝 (a j)))
    (hb : ∀j,Tendsto (fun N=>bN N j) atTop (𝓝 (b j)))
    (hexpand : ∀N j,j<N→b j-a j≤bN N j-aN N j)
    (htotal : ∀N,∑j∈Finset.range N,(bN N j-aN N j)≤∑'j,(b j-a j)) :
    Tendsto (fun N=>Real.exp (-(∑j∈Finset.range N,
      (realSubtractionPrimitive (bN N j)-realSubtractionPrimitive (aN N j)))/2)/2)
      atTop (𝓝 (infiniteNormalization a b)) := by
  simpa only [infiniteNormalization] using!
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_expanded_normalization_sum a b aN bN hab hN hs ha hb hexpand htotal).neg.div_const 2)).div_const 2

#print axioms infiniteGreenValue_ne_zero
#print axioms tendsto_expanded_gap_integrals
#print axioms tendsto_expanded_normalization

end Cantor.InverseSpectral.EndpointProduct
