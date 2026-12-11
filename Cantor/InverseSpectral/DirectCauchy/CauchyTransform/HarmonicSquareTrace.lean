module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PickFiniteTrace
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.Complex.Convex

/-! # Finite genuine NT traces from an actual harmonic square majorant

The canonical harmonic-conjugate theorem constructs A with Re A=H.
The actual quotient F/(A+1) is bounded; i(A+1) is a strict Pick function.
Canonical bounded Fatou and the already checked genuine Pick trace theorem
therefore give finite complex traces for F. No density, boundary value,
uniform convergence or trace class is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology

theorem norm_quotient_le_one_of_square_majorant {F A : ℂ → ℂ} {H : ℂ → ℝ}
    (hH0 : ∀z∈upperHalfPlaneSet,0≤H z)
    (hRe : EqOn (fun z => (A z).re) H upperHalfPlaneSet)
    (hmaj : ∀z∈upperHalfPlaneSet,‖F z‖^2≤H z)
    {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    ‖F z/(A z+1)‖≤1 := by
  have hr : 0<(A z+1).re := by simp only [add_re,one_re,hRe hz];linarith [hH0 z hz]
  have hn : A z+1≠0 := by intro he;rw [he,zero_re] at hr;exact lt_irrefl _ hr
  rw [norm_div,div_le_one (norm_pos_iff.mpr hn)]
  calc
    ‖F z‖≤H z+1 := by nlinarith [sq_nonneg (‖F z‖-1/2),hmaj z hz]
    _=(A z+1).re := by simp only [add_re,one_re,hRe hz]
    _≤‖A z+1‖ := re_le_norm _

theorem exists_finite_nontangential_trace_of_harmonic_square_majorant
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    {H : ℂ → ℝ} (hH : HarmonicOnNhd H upperHalfPlaneSet)
    (hH0 : ∀z∈upperHalfPlaneSet,0≤H z)
    (hmaj : ∀z∈upperHalfPlaneSet,‖F z‖^2≤H z) :
    ∃f : ℝ → ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,∀α : ℝ,Tendsto F (nontangentialFilter α x) (𝓝 (f x)) := by
  obtain ⟨A,hA,hRe⟩ := hH.exists_analyticOnNhd_re_eq_of_isSimplyConnected
    UpperHalfPlane.isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isSimplyConnected ⟨I,by simp⟩)
  have hden (z : ℂ) (hz : z∈upperHalfPlaneSet) : A z+1≠0 := by
    have hr : 0<(A z+1).re := by simp only [add_re,one_re,hRe hz];linarith [hH0 z hz]
    intro he
    rw [he,zero_re] at hr
    exact lt_irrefl _ hr
  let B : ℂ → ℂ := fun z => F z/(A z+1)
  have hB : DifferentiableOn ℂ B upperHalfPlaneSet :=
    hF.div (hA.differentiableOn.add_const 1) hden
  have hbound : ∀z∈upperHalfPlaneSet,‖B z‖≤1 :=
    fun z hz => norm_quotient_le_one_of_square_majorant hH0 hRe hmaj hz
  let P : ℂ → ℂ := fun z => I*(A z+1)
  have hP : DifferentiableOn ℂ P upperHalfPlaneSet :=
    (hA.differentiableOn.add_const 1).const_mul I
  have hPim : ∀z∈upperHalfPlaneSet,0<(P z).im := by
    intro z hz
    dsimp only [P]
    simp only [mul_im,I_re,I_im,add_re,one_re,zero_mul,one_mul,zero_add,hRe hz]
    linarith [hH0 z hz]
  obtain ⟨p,hpm,hpt⟩ := ae_exists_finite_nontangential_trace_of_pick hP hPim
  have hBm := aestronglyMeasurable_upperHalfPlaneBoundaryFun hB hbound
  refine ⟨fun x => upperHalfPlaneBoundaryFun B x*(-I*p x),
    hBm.mul (hpm.const_mul (-I)),?_⟩
  filter_upwards [hpt,ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hB hbound]
    with x hpx hbx
  intro alpha
  apply ((hbx alpha).mul (tendsto_const_nhds.mul (hpx alpha))).congr'
  have hc : nontangentialCone alpha ⊤ x∈nontangentialFilter alpha x := by
    rw [nontangentialFilter_def]
    exact self_mem_nhdsWithin
  filter_upwards [hc] with z hz
  have hzH : z∈upperHalfPlaneSet := (mem_nontangentialCone.mp hz).1
  have hI : -I*(I*(A z+1))=A z+1 := by rw [←mul_assoc];simp
  change B z*(-I*P z)=F z
  dsimp only [P]
  rw [hI]
  exact div_mul_cancel₀ _ (hden z hzH)

#print axioms norm_quotient_le_one_of_square_majorant
#print axioms exists_finite_nontangential_trace_of_harmonic_square_majorant

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
