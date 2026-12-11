module

public import Cantor.ThinSpectrum.GreenClassical
public import Cantor.ThinSpectrum.ExponentialKernel

/-!
# Actual exponentially bounded Green kernels

The kernels use the two actual Hill solutions and their nonzero Wronskian.
Both the solution kernel and its first derivative have the required two-sided
exponential bound. No spectral dichotomy is postulated.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Set

def hillGreenKernel (u v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2≤p.1 then (v p.1*u p.2)/hillWronskian u v
  else (u p.1*v p.2)/hillWronskian u v

def hillGreenDKernel (u v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2≤p.1 then (deriv v p.1*u p.2)/hillWronskian u v
  else (deriv u p.1*v p.2)/hillWronskian u v

theorem stronglyMeasurable_hillGreenKernel {u v : ℝ → ℂ}
    (hu : Continuous u) (hv : Continuous v) : StronglyMeasurable (hillGreenKernel u v) := by
  apply Measurable.stronglyMeasurable
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (by fun_prop) (by fun_prop)

theorem stronglyMeasurable_hillGreenDKernel {u v : ℝ → ℂ}
    (hu : Continuous u) (_hv : Continuous (deriv v)) (_hdu : Continuous (deriv u))
    (hvc : Continuous v) : StronglyMeasurable (hillGreenDKernel u v) := by
  apply Measurable.stronglyMeasurable
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (by fun_prop) (by fun_prop)

theorem hillGreenKernel_bound {u v : ℝ → ℂ} {K c : ℝ}
    (hbound : ∀ s t : ℝ,
      ‖v t*u s‖ ≤ K*Real.exp (-c*(t-s))) :
    ∀ x y, ‖hillGreenKernel u v (x,y)‖ ≤
      (K/‖hillWronskian u v‖)*Real.exp (-(c*|x-y|)) := by
  intro x y
  dsimp [hillGreenKernel]
  split_ifs with h
  · rw [norm_div,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (div_le_div_of_nonneg_right (hbound y x) (norm_nonneg _)).trans_eq (by rw [neg_mul]; ring)
  · rw [norm_div,mul_comm (u x) (v y),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    have he : -(c*-(x-y)) = -c*(y-x) := by ring
    rw [he]
    exact (div_le_div_of_nonneg_right (hbound x y) (norm_nonneg _)).trans_eq (by ring)

theorem hillGreenDKernel_bound {u v : ℝ → ℂ} {K c : ℝ}
    (hbound : ∀ s t : ℝ,
      ‖deriv v t*u s‖ ≤ K*Real.exp (-c*(t-s)) ∧
      ‖v t*deriv u s‖ ≤ K*Real.exp (-c*(t-s))) :
    ∀ x y, ‖hillGreenDKernel u v (x,y)‖ ≤
      (K/‖hillWronskian u v‖)*Real.exp (-(c*|x-y|)) := by
  intro x y
  dsimp [hillGreenDKernel]
  split_ifs with h
  · rw [norm_div,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (div_le_div_of_nonneg_right (hbound y x).1 (norm_nonneg _)).trans_eq (by rw [neg_mul]; ring)
  · rw [norm_div,mul_comm (deriv u x) (v y),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    have he : -(c*-(x-y)) = -c*(y-x) := by ring
    rw [he]
    exact (div_le_div_of_nonneg_right (hbound x y).2 (norm_nonneg _)).trans_eq (by ring)

theorem kernelIntegral_hillGreenKernel {u v f : ℝ → ℂ}
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t)) :
    kernelIntegral (hillGreenKernel u v) f = hillGreen u v f := by
  funext x
  have hleft : Integrable (fun y => (v x*u y)/hillWronskian u v*f y) := by
    convert huf.const_mul (v x/hillWronskian u v) using 1
    funext y
    ring
  have hright : Integrable (fun y => (u x*v y)/hillWronskian u v*f y) := by
    convert hvf.const_mul (u x/hillWronskian u v) using 1
    funext y
    ring
  dsimp [kernelIntegral,hillGreenKernel,hillGreen]
  simp_rw [ite_mul]
  change (∫ y : ℝ, (Iic x).piecewise
    (fun y => (v x*u y)/hillWronskian u v*f y)
    (fun y => (u x*v y)/hillWronskian u v*f y) y)=_
  rw [integral_piecewise measurableSet_Iic hleft.integrableOn hright.integrableOn]
  simp only [compl_Iic]
  have heq (a : ℂ) (w : ℝ → ℂ) (S : Set ℝ) :
      (∫ y in S, a*w y/hillWronskian u v*f y)=
      (a/hillWronskian u v)*(∫ y in S, w y*f y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  rw [heq,heq]
  ring

theorem kernelIntegral_hillGreenDKernel {u v f : ℝ → ℂ}
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t)) :
    kernelIntegral (hillGreenDKernel u v) f = hillGreenD u v f := by
  funext x
  have hleft : Integrable (fun y => (deriv v x*u y)/hillWronskian u v*f y) := by
    convert huf.const_mul (deriv v x/hillWronskian u v) using 1
    funext y
    ring
  have hright : Integrable (fun y => (deriv u x*v y)/hillWronskian u v*f y) := by
    convert hvf.const_mul (deriv u x/hillWronskian u v) using 1
    funext y
    ring
  dsimp [kernelIntegral,hillGreenDKernel,hillGreenD]
  simp_rw [ite_mul]
  change (∫ y : ℝ, (Iic x).piecewise
    (fun y => (deriv v x*u y)/hillWronskian u v*f y)
    (fun y => (deriv u x*v y)/hillWronskian u v*f y) y)=_
  rw [integral_piecewise measurableSet_Iic hleft.integrableOn hright.integrableOn]
  simp only [compl_Iic]
  have heq (a : ℂ) (w : ℝ → ℂ) (S : Set ℝ) :
      (∫ y in S, a*w y/hillWronskian u v*f y)=
      (a/hillWronskian u v)*(∫ y in S, w y*f y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  rw [heq,heq]
  ring

#print axioms stronglyMeasurable_hillGreenKernel
#print axioms stronglyMeasurable_hillGreenDKernel
#print axioms hillGreenKernel_bound
#print axioms hillGreenDKernel_bound
#print axioms kernelIntegral_hillGreenKernel
#print axioms kernelIntegral_hillGreenDKernel

end Cantor.ThinSpectrum
