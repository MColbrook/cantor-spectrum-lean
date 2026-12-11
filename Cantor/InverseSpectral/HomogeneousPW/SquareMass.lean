module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # A genuine square-pullback mass estimate

On the central interval the density is bounded. On each tail the true
square-root Jacobian is at most one half. This elementary estimate is
uniform in the number and location of the finite spectral gaps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Filter Metric
open scoped Topology

theorem integrable_square_comp_and_integral_le {f : ℝ→ℝ} (hfm : Measurable f)
    (hf : Integrable f) (hf0 : ∀x,0≤f x) {L : ℝ} (hL : ∀x,f x≤L) :
    Integrable (fun x=>f (x^2)) ∧ (∫x:ℝ,f (x^2))≤2*L+∫x:ℝ,f x := by
  let g : ℝ→ℝ:=fun x=>f (x^2)
  let d : ℝ→ℝ:=fun x=>1/(2*Real.sqrt x)
  have hgmeas : Measurable g:=hfm.comp (continuous_id.pow 2).measurable
  have hd (x : ℝ) (hx : x∈Ioi (1:ℝ)) : HasDerivWithinAt Real.sqrt (d x) (Ioi 1) x:=
    (Real.hasDerivAt_sqrt (by have hx' : 1<x:=hx; linarith)).hasDerivWithinAt
  have hsqrtImage : Real.sqrt '' Ioi (1:ℝ)=Ioi (1:ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change 1<Real.sqrt y
      rw [←Real.sqrt_one,Real.sqrt_lt_sqrt_iff zero_le_one]
      exact hy
    · intro hx
      refine ⟨x^2,by change 1<x^2; nlinarith [show 1<x from hx],Real.sqrt_sq (by linarith [show 1<x from hx])⟩
  have hdpos (x : ℝ) (hx : x∈Ioi (1:ℝ)) : 0≤d x ∧ d x≤1/2 := by
    have hsqrt : 1≤Real.sqrt x := by
      rw [←Real.sqrt_one,Real.sqrt_le_sqrt_iff (by linarith [show 1<x from hx])]
      exact hx.le
    constructor
    · dsimp [d]; positivity
    · dsimp [d]; apply (div_le_iff₀ (by positivity : 0<2*Real.sqrt x)).mpr; linarith
  have hweightedmeas : Measurable (fun x=>|d x| • g (Real.sqrt x)) := by
    have hdm : Measurable d:=measurable_const.div (measurable_const.mul Real.continuous_sqrt.measurable)
    exact (continuous_abs.measurable.comp hdm).smul
      (hgmeas.comp Real.continuous_sqrt.measurable)
  have hweightedbound (x : ℝ) (hx : x∈Ioi (1:ℝ)) :
      ‖|d x| • g (Real.sqrt x)‖≤(1/2:ℝ)*f x := by
    have hx0 : 0≤x:=by linarith [show 1<x from hx]
    simp only [g,Real.sq_sqrt hx0,smul_eq_mul,Real.norm_eq_abs,
      abs_of_nonneg (hdpos x hx).1,abs_of_nonneg (hf0 x),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    exact mul_le_mul_of_nonneg_right (hdpos x hx).2 (hf0 x)
  have hweighted : IntegrableOn (fun x=>|d x| • g (Real.sqrt x)) (Ioi (1:ℝ)) :=
    (hf.const_mul (1/2)).integrableOn.mono' hweightedmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hweightedbound)
  have hinj : InjOn Real.sqrt (Ioi (1:ℝ)) :=
    Real.strictMonoOn_sqrt.injOn.mono (fun x hx=>by change 0≤x; linarith [show 1<x from hx])
  have htail : IntegrableOn g (Ioi (1:ℝ)) := by
    rw [←hsqrtImage]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g).mpr hweighted
  have htailEq : (∫x in Ioi (1:ℝ),g x)=∫x in Ioi (1:ℝ),|d x| • g (Real.sqrt x) := by
    conv_lhs => rw [←hsqrtImage]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  have htailBound : (∫x in Ioi (1:ℝ),g x)≤(1/2)*(∫x:ℝ,f x) := by
    rw [htailEq]
    calc
      _≤∫x in Ioi (1:ℝ),(1/2:ℝ)*f x := by
        apply setIntegral_mono_on hweighted (hf.const_mul (1/2)).integrableOn measurableSet_Ioi
        intro x hx
        have hx0 : 0≤x:=by linarith [show 1<x from hx]
        simp only [g,Real.sq_sqrt hx0,smul_eq_mul,abs_of_nonneg (hdpos x hx).1]
        exact mul_le_mul_of_nonneg_right (hdpos x hx).2 (hf0 x)
      _=(1/2)*(∫x in Ioi (1:ℝ),f x) := integral_const_mul _ _
      _≤(1/2)*(∫x:ℝ,f x) := by
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (Filter.Eventually.of_forall hf0)) (by norm_num)
  have hcentral : IntegrableOn g (Ioc (0:ℝ) 1) :=
    IntegrableOn.of_bound (by simp) hgmeas.aestronglyMeasurable L
      (Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hf0 _)]; exact hL _))
  have hcentralBound : (∫x in Ioc (0:ℝ) 1,g x)≤L := by
    calc
      _≤∫_ in Ioc (0:ℝ) 1,L :=
        setIntegral_mono_on hcentral (integrableOn_const (by simp)) measurableSet_Ioc (fun x _=>hL _)
      _=L := by simp
  have hunion : Ioc (0:ℝ) 1∪Ioi 1=Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (hx|hx)
      · exact hx.1
      · linarith
    · intro hx
      rcases le_or_gt x 1 with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]; intro x hx hy; exact not_lt_of_ge hx.2 hy
  have hpositive : IntegrableOn g (Ioi (0:ℝ)) := by
    rw [←hunion]
    exact hcentral.union htail
  have hpositiveBound : (∫x in Ioi (0:ℝ),g x)≤L+(1/2)*(∫x:ℝ,f x) := by
    rw [←hunion,setIntegral_union hdis measurableSet_Ioi hcentral htail]
    linarith
  have hnegative : IntegrableOn g (Iic (0:ℝ)) := by
    rw [←Measure.map_neg_eq_self (volume:Measure ℝ)]
    let m : MeasurableEmbedding (fun x:ℝ=>-x):=(Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def,g,neg_sq,neg_preimage,neg_Iic,neg_zero] using
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpositive
  have hwhole : Integrable g := by
    have hh:=hnegative.union hpositive
    simpa only [Iic_union_Ioi,integrableOn_univ] using hh
  refine ⟨hwhole,?_⟩
  have heven : (∫x:ℝ,g x)=2*(∫x in Ioi (0:ℝ),g x) := by
    simpa only [g,sq_abs] using integral_comp_abs (f:=g)
  rw [heven]
  linarith

#print axioms integrable_square_comp_and_integral_le

end Cantor.InverseSpectral.HomogeneousPW
