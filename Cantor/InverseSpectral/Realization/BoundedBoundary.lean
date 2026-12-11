module

public import Cantor.InverseSpectral.Realization.PhaseBoundary
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic

/-!
# Finite boundary values of bounded holomorphic functions

Division by `z+i` puts a bounded holomorphic upper-half-plane function into
the genuine `H²` space. The canonical Hardy boundary theorem then constructs
its finite nontangential boundary values. The proof uses the exact L² norm
of the resolvent kernel, rather than assuming boundary limits.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

def regularizedUpper (F : ℂ → ℂ) (z : ℂ) : ℂ := F z/(z+I)

theorem regularizedUpper_memHardy {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hbound : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ 1) :
    MemUpperHalfPlaneHardy 2 (regularizedUpper F) := by
  have hd : DifferentiableOn ℂ (regularizedUpper F) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    exact (hF z hz).div (differentiableWithinAt_id.add_const I)
      (add_I_ne_zero_of_im_nonneg hz.le)
  apply MemUpperHalfPlaneHardy.of_eLpNorm_le hd (C := ENNReal.ofReal (Real.sqrt Real.pi))
    ENNReal.ofReal_lt_top
  intro y hy
  let w : ℂ := -((y+1 : ℝ) : ℂ)*I
  have hw : w.im = -(y+1) := by simp [w]
  have hwne : w.im ≠ 0 := by rw [hw]; linarith
  calc
    eLpNorm (fun x : ℝ => regularizedUpper F ((x : ℂ)+y*I)) 2 ≤
        eLpNorm (fun x : ℝ => ((x : ℂ)-w)⁻¹) 2 volume := by
      apply eLpNorm_mono_ae
      · exact (hd.continuousOn.comp_continuous (by fun_prop)
          (fun x : ℝ => show (x : ℂ)+y*I ∈ UpperHalfPlane.upperHalfPlaneSet by simpa using hy)).aestronglyMeasurable
      · filter_upwards [] with x
        have hz : (x : ℂ)+y*I ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hy
        have heq : ((x : ℂ)+y*I)+I = (x : ℂ)-w := by dsimp [w]; push_cast; ring
        rw [regularizedUpper, div_eq_mul_inv, norm_mul, heq]
        exact mul_le_of_le_one_left (norm_nonneg _) (hbound _ hz)
    _ = ENNReal.ofReal (Real.sqrt (Real.pi/|w.im|)) := eLpNorm_inv_ofReal_sub hwne
    _ ≤ ENNReal.ofReal (Real.sqrt Real.pi) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      rw [hw, abs_neg, abs_of_pos (by linarith : 0<y+1)]
      exact div_le_self Real.pi_pos.le (by linarith)

/-- Every bounded holomorphic upper-half-plane function has finite
nontangential boundary values almost everywhere, constructed by the genuine
Hardy-space boundary theorem. No boundary-value assumption is present. -/
theorem exists_ae_tendsto_bounded_upper {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hbound : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖F z‖ ≤ 1) :
    ∃ b : ℝ → ℂ, Measurable b ∧ ∀ᵐ x : ℝ ∂volume, ∀ alpha : ℝ,
      Tendsto F (nontangentialFilter alpha x) (𝓝 (b x)) := by
  obtain ⟨u,_,hu,_⟩ := (regularizedUpper_memHardy hF hbound).exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter
      ENNReal.one_lt_two ENNReal.ofNat_ne_top
  let b0 : ℝ → ℂ := fun x => ((x : ℂ)+I)*u x
  have hmb : AEStronglyMeasurable b0 (volume : Measure ℝ) :=
    (show Continuous (fun x : ℝ => (x : ℂ)+I) by fun_prop).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  refine ⟨hmb.mk b0, hmb.stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [hu, hmb.ae_eq_mk] with x hx heq
  intro alpha
  rw [← heq]
  change Tendsto F (nontangentialFilter alpha x) (𝓝 (((x : ℂ)+I)*u x))
  have hlinear : Tendsto (fun z : ℂ => z+I) (nontangentialFilter alpha x)
      (𝓝 ((x : ℂ)+I)) :=
    (continuous_id.add continuous_const).continuousAt.tendsto.mono_left
      (nontangentialFilter_le_nhds alpha x)
  have hlim := hlinear.mul (hx alpha)
  apply hlim.congr'
  have hc : nontangentialCone alpha ⊤ x ∈ nontangentialFilter alpha x := by
    rw [nontangentialFilter_def]
    exact self_mem_nhdsWithin
  filter_upwards [hc] with z hz
  have hzpos := (mem_nontangentialCone.mp hz).1
  dsimp [regularizedUpper]
  field_simp [add_I_ne_zero_of_im_nonneg hzpos.le]

#print axioms regularizedUpper_memHardy
#print axioms exists_ae_tendsto_bounded_upper

end Cantor.InverseSpectral.Realization
