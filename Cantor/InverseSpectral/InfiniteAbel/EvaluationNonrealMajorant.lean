module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Algebra
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelDuality
public import Cantor.InverseSpectral.InfiniteAbel.CriticalReferenceQuotient
public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.TwoSidedTrace
public import Cantor.InverseSpectral.DirectCauchy.ThreeFactorMajorant

/-! # An actual whole-domain harmonic bound for the evaluation source

The exact duality formula removes the critical-reference ambiguity:
the source equals the normalized numerator times the opposite-sheet
kernel times CT/Bcrit. Genuine global kernel-square bounds and the
proved critical quotient bound give one harmonic upper bound at every
nonreal point. The bound exists on the entire domain, including the
real nodes, so it also controls later removable singularities.
No global evaluation-differential extension is claimed here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex

theorem norm_normalized_difference_sq_le (f g c e : ℂ) :
    ‖f/c-g/e‖^2≤(2/‖c‖^2)*‖f‖^2+(2/‖e‖^2)*‖g‖^2 := by
  have hn := norm_sub_le (f/c) (g/e)
  rw [norm_div,norm_div] at hn
  have hs : ‖f/c-g/e‖^2≤(‖f‖/‖c‖+‖g‖/‖e‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  calc
    _≤(‖f‖/‖c‖+‖g‖/‖e‖)^2 := hs
    _≤2*(‖f‖/‖c‖)^2+2*(‖g‖/‖e‖)^2 := by nlinarith [sq_nonneg (‖f‖/‖c‖-‖g‖/‖e‖)]
    _=_ := by rw [div_pow,div_pow];ring

#print axioms norm_normalized_difference_sq_le

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_evaluation_numerator_square_majorant
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (theta psi : Divisors ℕ) :
    ∃H : ℂ→ℝ,HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤H w) ∧
      ∀w : ℂ,w.im≠0 → ‖d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)‖^2≤H w := by
  obtain ⟨V,hV,hV0,hVb⟩ := d.exists_actual_global_source_modulus_majorant hE hmin hU hgap hmu psi
  obtain ⟨W,hW,hW0,hWb⟩ := d.exists_actual_global_source_modulus_majorant hE hmin hU hgap hmu theta
  let a : ℝ := 2/‖d.sourceKernelBranch hE hmin hU psi (-1)‖^2
  let b : ℝ := 2/‖d.sourceKernelBranch hE hmin hU theta (-1)‖^2
  let H : ℂ→ℝ := fun w=>a*V w+b*W w
  have ha : 0≤a := by dsimp only [a];positivity
  have hb : 0≤b := by dsimp only [b];positivity
  have hH : HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ := by
    convert! (hV.const_smul (c := a)).add (hW.const_smul (c := b)) using 1
  refine ⟨H,hH,fun w hw=>add_nonneg (mul_nonneg ha (hV0 w hw)) (mul_nonneg hb (hW0 w hw)),?_⟩
  intro w hw
  have hwO : w∈(realCarrier (compactSpectrum E))ᶜ := fun h=>hw h.1
  have hcut := kelvinCoordinate_not_mem_ray_of_im_ne_zero hw
  have hpsi : ‖d.sourceKernelBranch hE hmin hU psi (kelvinCoordinate w)‖^2≤V w := by
    have h := hVb w hwO
    change d.sourceSquareLimit hE hmin hU psi (kelvinCoordinate w)≤V w at h
    rw [d.sourceSquareLimit_eq_slit hE hmin hU psi hcut] at h
    exact h
  have htheta : ‖d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)‖^2≤W w := by
    have h := hWb w hwO
    change d.sourceSquareLimit hE hmin hU theta (kelvinCoordinate w)≤W w at h
    rw [d.sourceSquareLimit_eq_slit hE hmin hU theta hcut] at h
    exact h
  exact (norm_normalized_difference_sq_le _ _ _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left hpsi ha) (mul_le_mul_of_nonneg_left htheta hb))

theorem evaluationSource_eq_dual_product
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta psi : Divisors ℕ)
    (mu : Measure (compactSpectrum E)) [IsFiniteMeasure mu]
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℂ} (hw : w∈evaluationSourceDomain) :
    d.evaluationSource hE hmin hU theta psi nu w=
      d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)*
        d.sourceKernelBranch hE hmin hU (-theta) (kelvinCoordinate w)*
          (resolventTransform (compactCauchyMeasure mu) w/
            d.referenceGreenProduct hE hmin hU (kelvinCoordinate w)) := by
  rw [d.evaluationSource_eq_expanded_rational hE hmin hU hgap theta psi mu nu hs hprod hw]
  have hd := d.sourceKernelBranch_duality hE hmin hU theta (kelvinCoordinate w)
  have hk := d.sourceKernelBranch_ne_zero hE hmin hU theta (kelvinCoordinate w)
  have hb : d.referenceGreenProduct hE hmin hU (kelvinCoordinate w)≠0 := Complex.exp_ne_zero _
  have hratio : d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)/
      d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)=
        d.sourceKernelBranch hE hmin hU (-theta) (kelvinCoordinate w)/
          d.referenceGreenProduct hE hmin hU (kelvinCoordinate w) := by
    apply (div_eq_div_iff hk hb).mpr
    rw [←hd,mul_comm]
  calc
    _=d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)*
        (d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)/
          d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w))*resolventTransform (compactCauchyMeasure mu) w := by ring
    _=_ := by rw [hratio];ring

theorem exists_actual_evaluation_nonreal_majorant
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z) :
    ∃gamma : ℝ,0<gamma ∧ ∃H : ℂ→ℝ,HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤H w) ∧
      ∀w : ℂ,w.im≠0 → ‖d.evaluationSource hE hmin hU theta psi nu w‖^gamma≤H w := by
  letI : IsProbabilityMeasure mu := hmu.1
  obtain ⟨U,hUH,hU0,hUb⟩ := d.exists_actual_evaluation_numerator_square_majorant hE hmin hU hgap hmu theta psi
  obtain ⟨V,hVH,hV0,hVb⟩ := d.exists_actual_global_source_modulus_majorant hE hmin hU hgap hmu (-theta)
  obtain ⟨beta,hbeta,hbeta1,W,hWH,hW0,hWb⟩ := d.exists_actual_critical_reference_quotient_majorant hE hmin hU hmu
  let H : ℂ→ℝ := fun w=>2+U w+V w+W w
  have hH : HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ := by
    simpa only [H,Pi.add_apply] using! (((harmonicOnNhd_const (2 : ℝ)).add hUH).add hVH).add hWH
  refine ⟨beta/3,by positivity,H,hH,?_,?_⟩
  · intro w hw
    dsimp only [H]
    linarith [hU0 w hw,hV0 w hw,hW0 w hw]
  · intro w hw
    have hw0 : w≠0 := fun h=>hw (by rw [h,zero_im])
    have hcut := kelvinCoordinate_not_mem_ray_of_im_ne_zero hw
    have hwO : w∈(realCarrier (compactSpectrum E))ᶜ := fun h=>hw h.1
    have hV : ‖d.sourceKernelBranch hE hmin hU (-theta) (kelvinCoordinate w)‖^2≤V w := by
      have h := hVb w hwO
      change d.sourceSquareLimit hE hmin hU (-theta) (kelvinCoordinate w)≤V w at h
      rw [d.sourceSquareLimit_eq_slit hE hmin hU (-theta) hcut] at h
      exact h
    rw [d.evaluationSource_eq_dual_product hE hmin hU hgap theta psi mu nu hs hprod ⟨hw0,hcut⟩,
      norm_mul,norm_mul]
    exact three_factor_rpow_le_sum (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hbeta (by linarith) (hU0 w hwO) (hV0 w hwO) (hW0 w hwO) (hUb w hw) hV (hWb w hw)

#print axioms exists_actual_evaluation_numerator_square_majorant
#print axioms evaluationSource_eq_dual_product
#print axioms exists_actual_evaluation_nonreal_majorant

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
