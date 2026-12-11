module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonDecay
public import Cantor.InverseSpectral.HomogeneousPW.BoundedLocalHarnack
public import Cantor.InverseSpectral.HomogeneousPW.AllocationFrontier

/-! # Actual quantitative Perron lower bounds from finite boundary mass

Finite frontier is proved for the actual allocations in AllocationFrontier.
It permits genuine continuous compact data inside the allocation. Its
Poisson integral, actual subsolution and uniform outer-circle decay give
the lower bound for all sufficiently large genuine bounded Denjoy domains.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal NNReal

theorem densityPoisson_local_lower {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) (hcompact : HasCompactSupport (fun x=>(f x:ℝ)))
    {c d kappa : ℝ} (hd : 0<d)
    (hsupport : Function.support (fun x=>(f x:ℝ))⊆Icc (c-2*d) (c+2*d))
    (hmass : kappa*d/4≤∫x,(f x:ℝ)) :
    kappa/(20*Real.pi)≤densityPoisson f ((c:ℂ)+(d:ℂ)*I) := by
  have hfr : Continuous (fun x=>(f x:ℝ)) := continuous_subtypeVal.comp hf
  have hfi : Integrable (fun x=>(f x:ℝ)) := hfr.integrable_of_hasCompactSupport hcompact
  have hint := (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((c:ℂ)+(d:ℂ)*I)).mul_bdd
    hfr.aestronglyMeasurable (Filter.Eventually.of_forall fun x=>by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (f x).coe_nonneg] using hf1 x)
  have hbound : (1/(5*Real.pi*d))*(∫x,(f x:ℝ))≤densityPoisson f ((c:ℂ)+(d:ℂ)*I) := by
    rw [densityPoisson_eq_integral hf,←integral_const_mul]
    apply integral_mono (hfi.const_mul _) hint
    intro x
    by_cases hx : (f x:ℝ)=0
    · simp only [hx,mul_zero,le_refl]
    · exact mul_le_mul_of_nonneg_right (poisson_kernel_lower_on_local_interval hd (hsupport hx)) (f x).coe_nonneg
  calc
    kappa/(20*Real.pi)=(kappa*d/4)/(5*Real.pi*d) := by field_simp;ring
    _ ≤(∫x,(f x:ℝ))/(5*Real.pi*d) := div_le_div_of_nonneg_right hmass (by positivity)
    _ ≤_ := by simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hbound

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal NNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_large_radius_perron_critical_lower (j : Fin N) {A : Set ℝ}
    (hfront : (frontier A).Finite)
    (hsub : A⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hmass : kappa*D.criticalRadius j/2≤volume.real A) :
    ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R →
      kappa/(40*Real.pi)≤D.boundedDenjoyPerron R A
        ((D.criticalRoot j:ℂ)+(D.criticalRadius j:ℂ)*I) := by
  have hd := D.criticalRadius_pos j
  have hvol : volume (interior A)=volume A := measure_interior_eq_of_finite_frontier hfront
  have hfiniteA : volume A≠∞ := measure_ne_top_of_subset (hsub.trans inter_subset_right)
    (by rw [volume_doubledInterval];exact ENNReal.ofReal_ne_top)
  have hfinite : volume (interior A)≠∞ := hvol ▸ hfiniteA
  have hmass' : kappa*D.criticalRadius j/4<volume.real (interior A) := by
    rw [Measure.real,hvol,←Measure.real]
    nlinarith [mul_pos hkappa hd]
  obtain ⟨f,hf,hcompact,hsupport,hf1,hint⟩ := exists_compact_boundary_density isOpen_interior hfinite
    (by positivity : 0≤kappa*D.criticalRadius j/4) hmass'
  have hsA : Function.support (fun x=>(f x:ℝ))⊆A := hsupport.trans interior_subset
  have hsI : Function.support (fun x=>(f x:ℝ))⊆
      Icc (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j) :=
    hsA.trans (hsub.trans inter_subset_right) |>.trans Ioo_subset_Icc_self
  have hbase := densityPoisson_local_lower hf hf1 hcompact hd hsI hint.le
  have heps : 0<kappa/(40*Real.pi) := by positivity
  obtain ⟨R1,hR1,houter⟩ := exists_large_circle_poisson_small hf hf1 hcompact heps
  let R0 := max R1 (|D.criticalRoot j|+3*D.criticalRadius j+1)
  refine ⟨R0,hR1.trans_le (le_max_left _ _),?_⟩
  intro R hR
  have hRbig : |D.criticalRoot j|+3*D.criticalRadius j<R := by
    have := (le_max_right R1 (|D.criticalRoot j|+3*D.criticalRadius j+1)).trans hR
    linarith
  have hzbox : ((D.criticalRoot j:ℂ)+(D.criticalRadius j:ℂ)*I)∈
      gapBox (D.criticalRoot j) (D.criticalRadius j) := by
    simp only [gapBox,mem_setOf_eq,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,
      zero_add,add_zero,neg_zero,sub_self,abs_zero,abs_of_pos hd]
    exact ⟨hd,by linarith⟩
  have hzΩ := D.critical_gapBox_subset_boundedDenjoyDomain j hRbig hzbox
  have hzim : 0<((D.criticalRoot j:ℂ)+(D.criticalRadius j:ℂ)*I).im := by
    simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using hd
  have hper := D.densityPoisson_sub_le_boundedDenjoyPerron hf hf1 (hsub.trans inter_subset_left) hsA heps
    (houter R ((le_max_left _ _).trans hR)) (subset_closure hzΩ) hzim
  have hscale : kappa/(20*Real.pi)-kappa/(40*Real.pi)=kappa/(40*Real.pi) := by field_simp;ring
  exact hscale ▸ (sub_le_sub_right hbase _).trans hper

#print axioms Cantor.InverseSpectral.HomogeneousPW.densityPoisson_local_lower
#print axioms exists_large_radius_perron_critical_lower

end Cantor.InverseSpectral.Realization.FiniteGapData
