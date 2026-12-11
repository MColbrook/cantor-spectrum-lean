module

public import Cantor.InverseSpectral.Realization.ComplexFundamental
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual globally continuous compact-forcing Green coefficients

Mathlib's continuity theorem for jointly continuous uniformly compactly
supported parameter integrals is applied to the genuine complex-energy
fundamental solutions. No coefficient continuity is supplied as an oracle.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.ComplexFundamental

open MeasureTheory Set

def crossTerm (V : ℝ → ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  (sine V z (min x y)*cosine V z (max x y)-
    cosine V z (min x y)*sine V z (max x y))/2

theorem continuous_crossTerm {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (fun p : ℂ × (ℝ × ℝ) => crossTerm V p.1 p.2.1 p.2.2) := by
  have hmin : Continuous (fun p : ℂ × (ℝ × ℝ) => (p.1,min p.2.1 p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.min continuous_snd.snd)
  have hmax : Continuous (fun p : ℂ × (ℝ × ℝ) => (p.1,max p.2.1 p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.max continuous_snd.snd)
  exact (((continuous_sine hV).comp hmin |>.mul ((continuous_cosine hV).comp hmax)).sub
    ((continuous_cosine hV).comp hmin |>.mul ((continuous_sine hV).comp hmax))).div_const 2

theorem continuous_compact_integral {g : ℂ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun z : ℂ => ∫x : ℝ, g z x*f x) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport f) hfs
  · exact (hg.mul (hf.comp continuous_snd)).continuousOn
  · intro z x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

theorem continuous_compact_star_integral {g : ℂ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) {f : ℝ → ℂ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (fun z : ℂ => ∫x : ℝ, g z x*star (f x)) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport f) hfs
  · exact (hg.mul (hf.star.comp continuous_snd)).continuousOn
  · intro z x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

def cosineCoefficient (V : ℝ → ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (∫x : ℝ, cosine V z x*star (f x))*(∫x : ℝ, cosine V z x*f x)

def sineCoefficient (V : ℝ → ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((∫x : ℝ, sine V z x*star (f x))*(∫x : ℝ, sine V z x*f x))/2

def crossCoefficient (V : ℝ → ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫p : ℝ × ℝ, crossTerm V z p.1 p.2*star (f p.1)*f p.2 ∂(volume.prod volume)

theorem continuous_cosineCoefficient {V : ℝ → ℝ} (hV : Continuous V)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (cosineCoefficient V f) :=
  (continuous_compact_star_integral (g := cosine V) (continuous_cosine hV) hf hfs).mul
    (continuous_compact_integral (g := cosine V) (continuous_cosine hV) hf hfs)

theorem continuous_sineCoefficient {V : ℝ → ℝ} (hV : Continuous V)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (sineCoefficient V f) :=
  ((continuous_compact_star_integral (g := sine V) (continuous_sine hV) hf hfs).mul
    (continuous_compact_integral (g := sine V) (continuous_sine hV) hf hfs)).div_const 2

theorem continuous_crossCoefficient {V : ℝ → ℝ} (hV : Continuous V)
    {f : ℝ → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (crossCoefficient V f) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport f ×ˢ tsupport f) (hfs.prod hfs)
  · exact (((continuous_crossTerm hV).mul (hf.star.comp continuous_snd.fst)).mul
      (hf.comp continuous_snd.snd)).continuousOn
  · intro z p _ hp
    by_cases hleft : p.1∈tsupport f
    · have hright : p.2∉tsupport f := fun hright => hp ⟨hleft,hright⟩
      simp [image_eq_zero_of_notMem_tsupport hright]
    · simp [image_eq_zero_of_notMem_tsupport hleft]

#print axioms continuous_crossTerm
#print axioms continuous_compact_integral
#print axioms continuous_compact_star_integral
#print axioms continuous_cosineCoefficient
#print axioms continuous_sineCoefficient
#print axioms continuous_crossCoefficient

end Cantor.InverseSpectral.Realization.ComplexFundamental
