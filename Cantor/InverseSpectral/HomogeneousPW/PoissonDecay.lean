module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonSubsolution
public import Cantor.InverseSpectral.HomogeneousPW.CompactBoundaryData

/-! # Actual uniform outer-circle decay of compact Poisson data

The explicit kernel bound is integrated against the genuine compactly
supported density. It supplies arbitrarily large outer circles on which
the continuous even Poisson extension is below any positive threshold.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal NNReal ComplexConjugate

theorem poisson_kernel_far_bound {M x : ℝ} (hM : 0≤M) {z : ℂ}
    (hz : 2*M<‖z‖) (hx : |x|≤M) :
    upperHalfPlanePoissonKernel z x≤4/(Real.pi*‖z‖) := by
  have hnorm : 0<‖z‖ := by linarith
  have htri : ‖z‖≤‖(x:ℂ)-z‖+|x| := by
    calc
      ‖z‖=‖((x:ℂ)-z)-(x:ℂ)‖ := by simp only [sub_sub_cancel_left,norm_neg]
      _ ≤‖(x:ℂ)-z‖+‖(x:ℂ)‖ := norm_sub_le _ _
      _ =_ := by rw [norm_real,Real.norm_eq_abs]
  have hq : 0<‖(x:ℂ)-z‖ := by linarith
  have hsq : ‖z‖^2≤4*‖(x:ℂ)-z‖^2 := by nlinarith [norm_nonneg ((x:ℂ)-z)]
  have him : z.im≤‖z‖ := (le_abs_self _).trans (abs_im_le_norm z)
  have hmass : z.im*‖z‖≤4*‖(x:ℂ)-z‖^2 :=
    (mul_le_mul_of_nonneg_right him (norm_nonneg z)).trans (by simpa only [pow_two] using hsq)
  rw [upperHalfPlanePoissonKernel_eq,normSq_eq_norm_sq]
  apply (div_le_div_iff₀ (by positivity) (by positivity : 0<Real.pi*‖z‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hmass Real.pi_pos.le]

theorem densityPoisson_far_bound {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) (hfi : Integrable (fun x=>(f x:ℝ)))
    {M : ℝ} (hM : 0≤M) (hsupport : ∀x,(f x:ℝ)≠0 → |x|≤M)
    {z : ℂ} (hz : 2*M<‖z‖) :
    densityPoisson f z≤4/(Real.pi*‖z‖)*(∫x,(f x:ℝ)) := by
  have hfr : Continuous (fun x=>(f x:ℝ)) := continuous_subtypeVal.comp hf
  have hint := (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z).mul_bdd
    hfr.aestronglyMeasurable (Filter.Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (f x).coe_nonneg] using hf1 x)
  rw [densityPoisson_eq_integral hf]
  calc
    _ ≤∫x,(4/(Real.pi*‖z‖))*(f x:ℝ) := integral_mono hint (hfi.const_mul _) (fun x=>by
      by_cases hx : (f x:ℝ)=0
      · simp only [hx,mul_zero,le_refl]
      · exact mul_le_mul_of_nonneg_right (poisson_kernel_far_bound hM hz (hsupport x hx)) (f x).coe_nonneg)
    _ =_ := integral_const_mul _ _

theorem evenDensityPoisson_far_bound {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) (hfi : Integrable (fun x=>(f x:ℝ)))
    {M : ℝ} (hM : 0≤M) (hsupport : ∀x,(f x:ℝ)≠0 → |x|≤M)
    {z : ℂ} (hz : 2*M<‖z‖) :
    evenDensityPoisson f z≤4/(Real.pi*‖z‖)*(∫x,(f x:ℝ)) := by
  rcases lt_trichotomy 0 z.im with him|him|him
  · rw [evenDensityPoisson_upper him]
    exact densityPoisson_far_bound hf hf1 hfi hM hsupport hz
  · have hzr : (z.re:ℂ)=z := by simpa only [him.symm,ofReal_zero,zero_mul,add_zero] using re_add_im z
    have hfzero : (f z.re:ℝ)=0 := by
      by_contra hn
      have hxm := hsupport z.re hn
      have hzn : ‖z‖=|z.re| := by rw [←hzr,norm_real,Real.norm_eq_abs,ofReal_re]
      linarith
    have hzvalue : evenDensityPoisson f z=0 := by rw [←hzr,evenDensityPoisson_real]; exact hfzero
    rw [hzvalue]
    exact mul_nonneg (by positivity) (integral_nonneg (fun x=>(f x).coe_nonneg))
  · rw [evenDensityPoisson_lower him]
    simpa only [norm_conj] using densityPoisson_far_bound hf hf1 hfi hM hsupport
      (z:=conj z) (by simpa only [norm_conj] using hz)

theorem exists_large_circle_poisson_small {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) (hcompact : HasCompactSupport (fun x=>(f x:ℝ)))
    {ε : ℝ} (hε : 0<ε) :
    ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R → ∀z∈sphere (0:ℂ) R,evenDensityPoisson f z≤ε := by
  have hfr : Continuous (fun x=>(f x:ℝ)) := continuous_subtypeVal.comp hf
  have hfi : Integrable (fun x=>(f x:ℝ)) := hfr.integrable_of_hasCompactSupport hcompact
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport (fun x=>(f x:ℝ))) from hcompact).isBounded.exists_norm_le
  let M' := max M 0
  have hM' : 0≤M' := le_max_right _ _
  have hs : ∀x,(f x:ℝ)≠0 → |x|≤M' := by
    intro x hx
    have hxm := hM x (subset_tsupport _ hx)
    have hxreal : |x|≤M := by simpa only [Real.norm_eq_abs] using hxm
    exact hxreal.trans (le_max_left _ _)
  let mass : ℝ := ∫x,(f x:ℝ)
  let R0 := max (2*M'+1) (4*mass/(Real.pi*ε)+1)
  refine ⟨R0,lt_of_lt_of_le (by linarith : 0<2*M'+1) (le_max_left _ _),?_⟩
  intro R hR z hz
  have hnorm : ‖z‖=R := by simpa only [mem_sphere,dist_zero_right] using hz
  have hMR : 2*M'<R := lt_of_lt_of_le (by linarith : 2*M'<2*M'+1) ((le_max_left _ _).trans hR)
  have hRp : 0<R := by linarith
  have hmassR : 4*mass/(Real.pi*ε)<R :=
    lt_of_lt_of_le (by linarith : 4*mass/(Real.pi*ε)<4*mass/(Real.pi*ε)+1) ((le_max_right _ _).trans hR)
  have hlast : 4/(Real.pi*R)*mass≤ε := by
    have hm := (div_lt_iff₀ (by positivity : 0<Real.pi*ε)).mp hmassR
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<Real.pi*R)]
    nlinarith
  exact (evenDensityPoisson_far_bound hf hf1 hfi hM' hs (by simpa only [hnorm] using hMR)).trans
    (by simpa only [hnorm] using hlast)

#print axioms poisson_kernel_far_bound
#print axioms densityPoisson_far_bound
#print axioms evenDensityPoisson_far_bound
#print axioms exists_large_circle_poisson_small

end Cantor.InverseSpectral.HomogeneousPW
