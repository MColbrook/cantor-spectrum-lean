module

public import Cantor.Operators.RealFundamental
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Actual compact-forcing tests detecting the finite band boundary -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex MeasureTheory Set
open Cantor.InverseSpectral.Realization.ComplexFundamental
open scoped BoundedContinuousFunction ComplexConjugate

theorem integral_star_forcing_of_real {g : ℝ → ℂ}
    (hg : ∀ x, conj (g x)=g x) (f : ℝ → ℂ) :
    (∫ x : ℝ, g x*star (f x))=conj (∫ x : ℝ, g x*f x) := by
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [map_mul,hg]

theorem cosineCoefficient_re_nonneg_real {V : ℝ → ℝ} (hV : Continuous V)
    (f : ℝ → ℂ) (E : ℝ) : 0≤(cosineCoefficient V f (E:ℂ)).re := by
  rw [cosineCoefficient,integral_star_forcing_of_real (complexCosine_conj_real hV E)]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg ((∫ x : ℝ, cosine V (E:ℂ) x*f x).re),
    sq_nonneg ((∫ x : ℝ, cosine V (E:ℂ) x*f x).im)]

theorem sineCoefficient_re_nonneg_real {V : ℝ → ℝ} (hV : Continuous V)
    (f : ℝ → ℂ) (E : ℝ) : 0≤(sineCoefficient V f (E:ℂ)).re := by
  rw [sineCoefficient,integral_star_forcing_of_real (complexSine_conj_real hV E)]
  have hnum : 0≤(conj (∫ x : ℝ, sine V (E:ℂ) x*f x)*
      (∫ x : ℝ, sine V (E:ℂ) x*f x)).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg ((∫ x : ℝ, sine V (E:ℂ) x*f x).re),
      sq_nonneg ((∫ x : ℝ, sine V (E:ℂ) x*f x).im)]
  simpa only [Complex.div_ofNat_re] using div_nonneg hnum (by norm_num : (0:ℝ)≤2)

def spectralTestBump : ContDiffBump (0:ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem exists_positive_cosineCoefficient_test {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    ∃ f : ℝ → ℂ, Continuous f ∧ HasCompactSupport f ∧
      0<(cosineCoefficient V f (E:ℂ)).re := by
  have hc : Continuous (fun x : ℝ => cosine V (E:ℂ) x) :=
    (continuous_cosine hV).comp (continuous_const.prodMk continuous_id)
  let g : ℝ → ℝ := fun x => (cosine V (E:ℂ) x).re^2*spectralTestBump x
  let f : ℝ → ℂ := fun x => ((cosine V (E:ℂ) x).re*spectralTestBump x:ℝ)
  have hb : Continuous spectralTestBump := spectralTestBump.continuous
  have hbc : HasCompactSupport spectralTestBump := spectralTestBump.hasCompactSupport
  have hg : Continuous g := (hc.re.pow 2).mul hb
  have hgc : HasCompactSupport g := hbc.mul_left
  have hgn : 0≤g := fun x => mul_nonneg (sq_nonneg _) spectralTestBump.nonneg
  have hb0 : spectralTestBump 0=1 :=
    spectralTestBump.one_of_mem_closedBall (by simp [spectralTestBump])
  have hg0 : g 0≠0 := by simp [g,hb0,cosine,flow]
  have hpos : 0<∫ x : ℝ, g x := hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc hgn hg0
  have hf : Continuous f := Complex.continuous_ofReal.comp (hc.re.mul hb)
  have hfs : HasCompactSupport f := (hbc.mul_left).comp_left (by simp : ((0:ℝ):ℂ)=0)
  have hcf : Integrable (fun x : ℝ => cosine V (E:ℂ) x*f x) :=
    (hc.mul hf).integrable_of_hasCompactSupport hfs.mul_left
  have hAre : (∫ x : ℝ, cosine V (E:ℂ) x*f x).re=∫ x : ℝ, g x := by
    calc
      _ = ∫ x : ℝ, (cosine V (E:ℂ) x*f x).re := (integral_re hcf).symm
      _ = _ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        change (cosine V (E:ℂ) x*((cosine V (E:ℂ) x).re*spectralTestBump x:ℝ)).re=
          (cosine V (E:ℂ) x).re^2*spectralTestBump x
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        ring
  have hApos : 0<(∫ x : ℝ, cosine V (E:ℂ) x*f x).re := by rwa [hAre]
  refine ⟨f,hf,hfs,?_⟩
  rw [cosineCoefficient,integral_star_forcing_of_real (complexCosine_conj_real hV E)]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_pos_of_pos hApos,sq_nonneg ((∫ x : ℝ, cosine V (E:ℂ) x*f x).im)]

end Cantor.Operators

#print axioms Cantor.Operators.integral_star_forcing_of_real
#print axioms Cantor.Operators.cosineCoefficient_re_nonneg_real
#print axioms Cantor.Operators.sineCoefficient_re_nonneg_real
#print axioms Cantor.Operators.exists_positive_cosineCoefficient_test
