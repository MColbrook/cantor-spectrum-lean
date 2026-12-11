module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The quantitative Poisson step in Jones--Marshall Lemma 3.2

The extension here is the canonical actual upper-half-plane Poisson
integral of Lebesgue measure restricted to the allocated measurable set.
It is not a postulated harmonic measure on a multiply connected domain.
The latter domain comparison is a separate obligation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace
open scoped Topology ENNReal

theorem poisson_kernel_lower_on_local_interval {c d x : ℝ} (hd : 0<d)
    (hx : x∈Icc (c-2*d) (c+2*d)) :
    1/(5*Real.pi*d)≤upperHalfPlanePoissonKernel ((c:ℂ)+(d:ℂ)*I) x := by
  have hsq : (x-c)^2≤4*d^2 := by
    have := mul_nonneg (by linarith [hx.1] : 0≤x-c+2*d)
      (by linarith [hx.2] : 0≤2*d-(x-c))
    nlinarith
  have hnorm : normSq ((x:ℂ)-((c:ℂ)+(d:ℂ)*I))=(x-c)^2+d^2 := by
    simp [Complex.normSq_apply]
    ring
  rw [upperHalfPlanePoissonKernel_eq,hnorm]
  simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]
  apply (div_le_div_iff₀ (by positivity : 0<5*Real.pi*d) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

theorem allocated_poisson_lower {A : Set ℝ} (hA : MeasurableSet A) {c d kappa : ℝ}
    (hd : 0<d) (hsub : A⊆Icc (c-2*d) (c+2*d))
    (hmass : kappa*d/2≤volume.real A) :
    kappa/(10*Real.pi)≤upperHalfPlanePoissonIntegral (volume.restrict A) ((c:ℂ)+(d:ℂ)*I) := by
  have hfinite : volume A≠∞ := ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)
  have hint := (isPoissonFinite_volume.mono (Measure.restrict_le_self (s:=A)))
    |>.integrable_upperHalfPlanePoissonKernel ((c:ℂ)+(d:ℂ)*I)
  have hbound := setIntegral_ge_of_const_le_real hA hfinite
    (fun x hx=>poisson_kernel_lower_on_local_interval hd (hsub hx)) hint
  rw [upperHalfPlanePoissonIntegral_def]
  calc
    kappa/(10*Real.pi)=(kappa*d/2)/(5*Real.pi*d) := by field_simp; ring
    _ ≤volume.real A/(5*Real.pi*d) := div_le_div_of_nonneg_right hmass (by positivity)
    _ ≤∫x in A, upperHalfPlanePoissonKernel ((c:ℂ)+(d:ℂ)*I) x := by
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hbound

theorem allocated_poisson_harmonic (A : Set ℝ) :
    HarmonicOnNhd (upperHalfPlanePoissonIntegral (volume.restrict A))
      UpperHalfPlane.upperHalfPlaneSet := harmonicOnNhd_upperHalfPlanePoissonIntegral _

#print axioms poisson_kernel_lower_on_local_interval
#print axioms allocated_poisson_lower
#print axioms allocated_poisson_harmonic

end Cantor.InverseSpectral.HomogeneousPW
