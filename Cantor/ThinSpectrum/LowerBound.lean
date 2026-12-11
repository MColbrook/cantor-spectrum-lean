module

public import Cantor.Operators.FreeSelfAdjoint
public import Cantor.Operators.CanonicalSpectrumBridge
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-! # The genuine continuum kinetic energy is nonnegative

The actual inverse Bessel multiplier takes values in [0,1]. Plancherel
and actual L2 multiplication show re<source-f,f> is nonnegative for
f=R source. The proved exact Bessel formula, including (2 pi)^2,
therefore proves nonnegativity of the actual H2 negative Laplacian.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators MeasureTheory FourierTransform
open scoped BoundedContinuousFunction InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem re_inner_potential_complement_nonneg (W : X →ᵇ ℝ)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (f : L2Space X) :
    0 ≤ (⟪f-potentialOp W f,potentialOp W f⟫_ℂ).re := by
  rw [L2.inner_def]
  have hre : (∫ x : X, ⟪(f-potentialOp W f) x,(potentialOp W f) x⟫_ℂ).re=
      ∫ x : X, (⟪(f-potentialOp W f) x,(potentialOp W f) x⟫_ℂ).re := by
    simpa only using! (Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) (f-potentialOp W f) (potentialOp W f))).symm
  rw [hre]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub f (potentialOp W f),potentialOp_ae W f] with x hsub hmul
  simp only [Pi.sub_apply,Pi.zero_apply] at hsub ⊢
  rw [hsub,hmul]
  have hid : (⟪f x-(W x:ℂ)*f x,(W x:ℂ)*f x⟫_ℂ).re=
      W x*(1-W x)*((f x).re^2+(f x).im^2) := by
    simp [RCLike.inner_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (hW x).1 (sub_nonneg.mpr (hW x).2))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem inverseBessel_complement_nonneg (f : L2Space X) :
    0 ≤ (⟪f-inverseBessel X f,inverseBessel X f⟫_ℂ).re := by
  rw [← Lp.inner_fourier_eq (f-inverseBessel X f) (inverseBessel X f)]
  simp only [fourier_sub,inverseBessel_apply,fourier_fourierInv_eq]
  apply re_inner_potential_complement_nonneg
  intro x
  constructor
  · simp only [inverseBesselSymbol_apply]
    positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (sq_nonneg ‖x‖)) (by norm_num)

theorem negativeLaplacian_re_inner_nonneg (f : h2Domain X) :
    0 ≤ (⟪negativeLaplacian X f,(f:L2Space X)⟫_ℂ).re := by
  have h := inverseBessel_complement_nonneg (besselSource X f)
  rw [inverseBessel_besselSource] at h
  rw [negativeLaplacian_besselSource,inner_smul_left_eq_smul]
  rw [Complex.smul_re]
  exact mul_nonneg (sq_nonneg _) h

theorem schrodinger_re_inner_lower (V : X →ᵇ ℝ) (f : (schrodinger V).domain) :
    (-‖V‖)*‖(f:L2Space X)‖^2 ≤ (⟪schrodinger V f,(f:L2Space X)⟫_ℂ).re := by
  let g : h2Domain X := ⟨f.val,f.property⟩
  have hfree := negativeLaplacian_re_inner_nonneg g
  have hpot : |(⟪potentialOp V (f:L2Space X),(f:L2Space X)⟫_ℂ).re| ≤
      ‖V‖*‖(f:L2Space X)‖^2 := by
    calc
      _ ≤ ‖⟪potentialOp V (f:L2Space X),(f:L2Space X)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖potentialOp V (f:L2Space X)‖*‖(f:L2Space X)‖ := norm_inner_le_norm _ _
      _ ≤ (‖V‖*‖(f:L2Space X)‖)*‖(f:L2Space X)‖ :=
        mul_le_mul_of_nonneg_right (potentialOp_apply_norm_le V _) (norm_nonneg _)
      _ = _ := by ring
  rw [schrodinger_action,inner_add_left,Complex.add_re]
  change (-‖V‖)*‖(f:L2Space X)‖^2 ≤
    (⟪negativeLaplacian X g,(f:L2Space X)⟫_ℂ).re+
      (⟪potentialOp V (f:L2Space X),(f:L2Space X)⟫_ℂ).re
  nlinarith [neg_abs_le (⟪potentialOp V (f:L2Space X),(f:L2Space X)⟫_ℂ).re]

theorem schrodingerSpectrum_subset_Ici_neg_norm (V : X →ᵇ ℝ) :
    schrodingerSpectrum V ⊆ Set.Ici (-‖V‖) := by
  have h : (schrodinger V).realSpectrum ⊆ Set.Ici (-‖V‖) :=
    ((schrodinger_isSelfAdjoint X V).realSpectrum_subset_Ici_iff (-‖V‖)).mpr
      (schrodinger_re_inner_lower V)
  simpa only [schrodingerSpectrum,realSpectrum_eq_canonical] using h

#print axioms re_inner_potential_complement_nonneg
#print axioms inverseBessel_complement_nonneg
#print axioms negativeLaplacian_re_inner_nonneg
#print axioms schrodinger_re_inner_lower
#print axioms schrodingerSpectrum_subset_Ici_neg_norm

end Cantor.ThinSpectrum
