module

public import Cantor.Operators.FiniteGapExclusion
public import Cantor.Operators.PositiveBandTest
public import Cantor.Operators.NonrealBoundarySpectrum
public import Cantor.Operators.FiniteBandTopology
import all Mathlib.Basic.Complex.Basic

/-!
# Actual inclusion of every prescribed finite band

The test forcing is constructed with positive cosine coefficient. Both actual
Weyl references have positive imaginary boundary value where the rational
datum is positive. The exact actual scalar resolvent consequently has a
nonreal limit; real-resolvent continuity forces spectral membership. The
proved finite-band endpoint approximation and actual spectral closedness
include all endpoints. Together with actual gap exclusion this gives equality.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Metric Set TauCeti Cantor.Operators
open scoped BoundedContinuousFunction Topology InnerProductSpace

variable {N : ℕ} (D : FiniteGapData N)

theorem mem_finiteTracePotential_spectrum_of_rational_pos {E : ℝ}
    (hpos : 0<D.realInitialRational E) :
    E∈schrodingerSpectrum (D.finiteTracePotential (physicalDirection N)) := by
  let V : ℝ →ᵇ ℝ := D.finiteTracePotential (physicalDirection N)
  obtain ⟨f,hf,hfs,hfc⟩ := exists_positive_cosineCoefficient_test V.continuous E
  have hfm : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hfs
  let fL : L2Space ℝ := hfm.toLp f
  have hfae : fL =ᵐ[volume] f := hfm.coeFn_toLp
  let L : ℂ := D.initialGreenValue (E:ℂ)*ComplexFundamental.cosineCoefficient V f (E:ℂ)+
    D.initialWeylValue (E:ℂ)*ComplexFundamental.sineCoefficient V f (E:ℂ)+
    ComplexFundamental.crossCoefficient V f (E:ℂ)
  have hLim : 0<L.im := by
    dsimp only [L]
    simp only [Complex.add_im,Complex.mul_im,cosineCoefficient_im_zero_real V.continuous,
      sineCoefficient_im_zero_real V.continuous,crossCoefficient_im_zero_real V.continuous,
      mul_zero,zero_add,add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (D.initialGreenValue_im_pos_real hpos) hfc)
      (mul_nonneg (D.initialWeylValue_im_pos_real hpos).le
        (sineCoefficient_re_nonneg_real V.continuous f E))
  let zseq : ℕ → ℂ := fun n => (E:ℂ)+(1/((n:ℝ)+1):ℝ)*Complex.I
  have hy : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Tendsto zseq atTop (𝓝 (E:ℂ)) := by
    simpa only [zseq,Function.comp_apply,Complex.ofReal_zero,zero_mul,add_zero] using
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto 0).comp hy).mul tendsto_const_nhds)
  have hzpos (n : ℕ) : 0<(zseq n).im := by
    simp only [zseq,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    positivity
  have hc := (ComplexFundamental.continuous_cosineCoefficient V.continuous hf hfs).continuousAt.tendsto.comp hz
  have hs := (ComplexFundamental.continuous_sineCoefficient V.continuous hf hfs).continuousAt.tendsto.comp hz
  have hh := (ComplexFundamental.continuous_crossCoefficient V.continuous hf hfs).continuousAt.tendsto.comp hz
  have hg := (D.continuousAt_initialGreenValue_real hpos).tendsto.comp hz
  have hm := (D.continuousAt_initialWeylValue_real hpos).tendsto.comp hz
  have hraw := ((hg.mul hc).add (hm.mul hs)).add hh
  have hvalue : Tendsto (fun n => -⟪fL,(schrodinger V).resolvent (zseq n) fL⟫_ℂ) atTop (𝓝 L) :=
    hraw.congr' (Filter.Eventually.of_forall fun n =>
      (D.finite_neg_inner_resolvent_expansion (hzpos n) hf hfs fL hfae).symm)
  have hcanon := mem_realSpectrum_of_nonreal_scalar_boundary_limit (schrodinger V)
    (schrodinger_isSelfAdjoint ℝ V) fL E hz hvalue (ne_of_gt hLim)
  simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using hcanon

theorem finiteBands_subset_finiteTracePotential_spectrum :
    D.finiteBands⊆schrodingerSpectrum (D.finiteTracePotential (physicalDirection N)) := by
  have hclosed : IsClosed (schrodingerSpectrum (D.finiteTracePotential (physicalDirection N))) := by
    simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using
      Cantor.TensorSpectrum.isClosed_realSpectrum
        (schrodinger_isSelfAdjoint ℝ (D.finiteTracePotential (physicalDirection N)))
  apply D.finiteBands_subset_of_closed_contains_strict hclosed
  intro E hE hgap
  exact D.mem_finiteTracePotential_spectrum_of_rational_pos (D.realInitialRational_pos hE hgap)

theorem finiteTracePotential_spectrum_eq_finiteBands :
    schrodingerSpectrum (D.finiteTracePotential (physicalDirection N))=D.finiteBands :=
  Set.Subset.antisymm D.finiteTracePotential_spectrum_subset_finiteBands
    D.finiteBands_subset_finiteTracePotential_spectrum

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.mem_finiteTracePotential_spectrum_of_rational_pos
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteBands_subset_finiteTracePotential_spectrum
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteTracePotential_spectrum_eq_finiteBands
