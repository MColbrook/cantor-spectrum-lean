module

public import Cantor.Operators.FiniteWeylBoundary
public import Cantor.Operators.RealBoundarySpectrum
public import Cantor.Operators.RealFundamental
public import Cantor.InverseSpectral.Realization.FinitePureAC

/-!
# Actual exclusion of all prescribed finite spectral gaps

The negative rational sign supplies a genuine local continuous real Weyl
branch. The exact actual Green matrix element has real boundary values there.
Stieltjes--Perron and actual compact-forcing density exclude the energy from
the genuine Schrödinger spectrum. No spectral realization premise is used.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Metric Set TauCeti Cantor.Operators
open scoped BoundedContinuousFunction Topology InnerProductSpace

variable {N : ℕ} (D : FiniteGapData N)

theorem not_mem_finiteTracePotential_spectrum_of_rational_neg {E : ℝ}
    (hneg : D.realInitialRational E<0) :
    E∉schrodingerSpectrum (D.finiteTracePotential (physicalDirection N)) := by
  let V : ℝ →ᵇ ℝ := D.finiteTracePotential (physicalDirection N)
  have hneg0 : (D.initialRational (E:ℂ)).re<0 := by
    simpa [D.initialRational_ofReal] using hneg
  have hR : D.initialRational (E:ℂ)≠0 := by intro h; simp [h] at hneg0
  have hnear : ∀ᶠ z : ℂ in 𝓝 (E:ℂ), (D.initialRational z).re<0 :=
    (D.continuousAt_initialRational_of_ne_zero hR).re.eventually_lt_const hneg0
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r : ℝ := epsilon/4
  have hr : 0<r := by dsimp only [r]; positivity
  have hrect : ∀ z∈Icc (E-r) (E+r) ×ℂ Icc 0 r, (D.initialRational z).re<0 := by
    intro z hz
    have hre : |z.re-E|≤r := abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have him : |z.im|≤r := abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩
    apply hball
    rw [mem_ball,dist_eq_norm]
    calc
      _ ≤ |(z-(E:ℂ)).re|+|(z-(E:ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r+r := by simpa only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
          Complex.ofReal_im,sub_zero] using add_le_add hre him
      _ < epsilon := by dsimp only [r]; linarith
  apply not_mem_schrodingerSpectrum_of_compact_forcing_real_boundary V hr
  intro f hf hfs fL hfae
  let Fext : ℂ → ℂ := fun z =>
    (-1/(2*D.negativeWeylBranch z))*ComplexFundamental.cosineCoefficient V f z+
      D.negativeWeylBranch z*ComplexFundamental.sineCoefficient V f z+
      ComplexFundamental.crossCoefficient V f z
  let F : ℂ → ℂ := fun z => if 0<z.im then -⟪fL,(schrodinger V).resolvent z fL⟫_ℂ else Fext z
  have hc := ComplexFundamental.continuous_cosineCoefficient V.continuous hf hfs
  have hs := ComplexFundamental.continuous_sineCoefficient V.continuous hf hfs
  have hh := ComplexFundamental.continuous_crossCoefficient V.continuous hf hfs
  have hFext : ContinuousOn Fext (Icc (E-r) (E+r) ×ℂ Icc 0 r) := by
    intro z hz
    have hm := D.continuousAt_negativeWeylBranch (hrect z hz)
    have hm0 : D.negativeWeylBranch z≠0 := by
      intro heq
      have hp := principalHalfRoot_re_pos (by simpa using neg_pos.mpr (hrect z hz) :
        0<(-D.initialRational z).re)
      have h := congrArg Complex.re heq
      simp only [negativeWeylBranch,Complex.neg_re,Complex.zero_re] at h
      linarith
    have hext : ContinuousAt Fext z :=
      (((continuousAt_const.div (continuousAt_const.mul hm)
        (mul_ne_zero (by norm_num) hm0)).mul hc.continuousAt).add
        (hm.mul hs.continuousAt)).add hh.continuousAt
    exact hext.continuousWithinAt
  have hFeq : EqOn F Fext (Icc (E-r) (E+r) ×ℂ Icc 0 r) := by
    intro z hz
    by_cases hzi : 0<z.im
    · simp only [F,ite_eq_left hzi]
      rw [D.finite_neg_inner_resolvent_expansion hzi hf hfs fL hfae,
        initialGreenValue,D.initialWeylValue_eq_negativeBranch hzi (hrect z hz)]
    · simp only [F,ite_eq_right hzi]
  refine ⟨F,r,hr,?_,hFext.im.congr (fun z hz => congrArg Complex.im (hFeq hz)),?_⟩
  · intro z hz
    exact ite_eq_left hz
  · intro t ht
    have htRect : (t:ℂ)∈Icc (E-r) (E+r) ×ℂ Icc 0 r := by
      exact ⟨ht,by simpa using (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩)⟩
    have htneg : D.realInitialRational t<0 := by
      simpa [D.initialRational_ofReal] using hrect (t:ℂ) htRect
    rw [hFeq htRect]
    simp [Fext,Complex.add_im,Complex.mul_im,Complex.div_im,
      D.negativeWeylBranch_im_zero_real htneg,cosineCoefficient_im_zero_real V.continuous,
      sineCoefficient_im_zero_real V.continuous,crossCoefficient_im_zero_real V.continuous]

theorem not_mem_finiteTracePotential_spectrum_of_not_mem_bands {E : ℝ} (hE : E∉D.finiteBands) :
    E∉schrodingerSpectrum (D.finiteTracePotential (physicalDirection N)) :=
  D.not_mem_finiteTracePotential_spectrum_of_rational_neg (D.realInitialRational_neg_of_not_mem hE)

theorem finiteTracePotential_spectrum_subset_finiteBands :
    schrodingerSpectrum (D.finiteTracePotential (physicalDirection N))⊆D.finiteBands := by
  intro E hE
  by_contra hn
  exact D.not_mem_finiteTracePotential_spectrum_of_not_mem_bands hn hE

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.not_mem_finiteTracePotential_spectrum_of_rational_neg
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteTracePotential_spectrum_subset_finiteBands
