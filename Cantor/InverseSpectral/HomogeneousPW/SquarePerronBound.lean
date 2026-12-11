module

public import Cantor.InverseSpectral.HomogeneousPW.SquarePerronDensity
public import Cantor.InverseSpectral.HomogeneousPW.SquareBoundaryExceptions
public import Cantor.InverseSpectral.HomogeneousPW.PoissonIntegralUpper

/-! # Uniform negative-axis bounds for the actual harmonic allocation

The actual boundary density is controlled by the allocation mass plus
the finite gap mass. The square-root change of variables, not a
fixed-pole Green bound, supplies the factor `1/y` needed for the Martin
normalization at the negative energy `-y²`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem measurableSet_finiteOpenGaps : MeasurableSet D.finiteOpenGaps:=
  MeasurableSet.iUnion (fun _=>measurableSet_Ioo)

theorem isBounded_finiteOpenGaps : IsBounded D.finiteOpenGaps := by
  apply (isCompact_iUnion (fun j : Fin N=>(isCompact_Icc : IsCompact (Icc (D.left j) (D.right j))))).isBounded.subset
  exact iUnion_mono (fun _=>Ioo_subset_Icc_self)

theorem finiteOpenGaps_mass_le : volume.real D.finiteOpenGaps≤∑j : Fin N,(D.right j-D.left j) := by
  calc
    _≤∑j : Fin N,volume.real (Ioo (D.left j) (D.right j)):=measureReal_iUnion_fintype_le _
    _=_:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr (D.width_pos j).le)]

theorem square_perron_sum_negative_axis_le {J : Type*} [Fintype J] {R : ℝ} (hR : 0<R)
    (A : J→Set ℝ) (hAin : ∀j,realBoundarySet (A j)⊆ball (0:ℂ) R)
    (hAm : ∀j,MeasurableSet (A j)) (hAb : ∀j,IsBounded (A j))
    (hfront : ∀j,(frontier (A j)).Finite) {L : ℝ} (hL : 0≤L)
    (hoverlap : ∀x:ℝ,(∑j,(A j).indicator (fun _=>(1:ℝ)) x)≤L) {y : ℝ} (hy : 0<y) :
    y*(∑j,D.exhaustedDenjoyPerron R (A j) (-(y^2:ℝ):ℂ))≤
      (4*L+(∑j,volume.real (A j))+L*volume.real D.finiteOpenGaps)/Real.pi := by
  classical
  let f : ℝ→ℝ:=fun x=>∑j,(A j).indicator (fun _=>(1:ℝ)) x
  let h : ℝ→ℝ:=D.finiteOpenGaps.indicator (fun _=>(1:ℝ))
  have hterm (j : J) : Integrable ((A j).indicator (fun _=>(1:ℝ))) :=
    (integrableOn_const (ne_of_lt (hAb j).measure_lt_top)).integrable_indicator (hAm j)
  have hfm : Measurable f:=Finset.measurable_sum _ (fun j _=>measurable_const.indicator (hAm j))
  have hfi : Integrable f:=integrable_finsetSum _ (fun j _=>hterm j)
  have hf0 (x : ℝ) : 0≤f x:=Finset.sum_nonneg (fun j _=>Set.indicator_nonneg (fun _ _=>zero_le_one) x)
  have hfint : (∫x:ℝ,f x)=∑j,volume.real (A j) := by
    rw [show f=(fun x=>∑j,(A j).indicator (fun _=>(1:ℝ)) x) from rfl,integral_finsetSum _ (fun j _=>hterm j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator (hAm j)]
    simp [Measure.real]
  have hhm : Measurable h:=measurable_const.indicator D.measurableSet_finiteOpenGaps
  have hhi : Integrable h:=
    (integrableOn_const (ne_of_lt D.isBounded_finiteOpenGaps.measure_lt_top)).integrable_indicator D.measurableSet_finiteOpenGaps
  have hh0 (x : ℝ) : 0≤h x:=Set.indicator_nonneg (fun _ _=>zero_le_one) x
  have hh1 (x : ℝ) : h x≤1:=by simp only [h,Set.indicator_apply];split_ifs <;> norm_num
  have hhint : (∫x:ℝ,h x)=volume.real D.finiteOpenGaps := by
    rw [show h=D.finiteOpenGaps.indicator (fun _=>(1:ℝ)) from rfl,integral_indicator D.measurableSet_finiteOpenGaps]
    simp [Measure.real]
  obtain ⟨hfs,hfsbound⟩:=integrable_square_comp_and_integral_le hfm hfi hf0 hoverlap
  obtain ⟨hhs,hhsbound⟩:=integrable_square_comp_and_integral_le hhm hhi hh0 hh1
  let q : ℝ→ℝ:=fun x=>f (x^2)+L*h (x^2)
  have hqi : Integrable q:=hfs.add (hhs.const_mul L)
  have hq0 (x : ℝ) : 0≤q x:=add_nonneg (hf0 _) (mul_nonneg hL (hh0 _))
  have hqmass : (∫x:ℝ,q x)≤4*L+(∑j,volume.real (A j))+L*volume.real D.finiteOpenGaps := by
    rw [show q=(fun x=>f (x^2)+L*h (x^2)) from rfl,integral_add hfs (hhs.const_mul L),integral_const_mul]
    rw [hfint] at hfsbound
    rw [hhint] at hhsbound
    nlinarith [mul_le_mul_of_nonneg_left hhsbound hL]
  obtain ⟨w,hwm,hwb,hrep,hbound⟩:=D.exists_squarePerron_density hR A hAin hAb hL hoverlap
  have hwq : ∀ᵐx:ℝ,w x≤q x := by
    filter_upwards [hbound,ae_square_closure_indicators_eq A hfront] with x hx hxeq
    apply hx.2.trans_eq
    dsimp [q,f,h]
    congr 1
    exact Finset.sum_congr rfl (fun j _=>hxeq j)
  have hboundy:=poisson_integral_mul_height_le hwm hwb hqi hq0 (hbound.mono (fun _ hx=>hx.1)) hwq hy
  have hsq : ((y:ℂ)*I)^2=(-(y^2:ℝ):ℂ) := by simp [mul_pow]
  rw [←hrep ((y:ℂ)*I) (by simpa using hy)] at hboundy
  simp only [squarePerronSum,hsq] at hboundy
  exact hboundy.trans (div_le_div_of_nonneg_right hqmass Real.pi_pos.le)

#print axioms finiteOpenGaps_mass_le
#print axioms square_perron_sum_negative_axis_le

end Cantor.InverseSpectral.Realization.FiniteGapData
