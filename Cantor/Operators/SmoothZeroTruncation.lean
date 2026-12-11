module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Constructed smooth zero-neighborhood truncations

The derivative is an explicit smooth transition of t²/epsilon². Its
primitive is zero near zero, has derivative one at large absolute values,
and has monotone derivatives as epsilon decreases. These actual functions
will give compactly supported approximations to classical zero-boundary
solutions in the Green reciprocity argument.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped Topology ContDiff

def zeroTruncationSlope (epsilon t : ℝ) : ℝ :=
  Real.smoothTransition (t^2/epsilon^2-1)

def zeroTruncation (epsilon t : ℝ) : ℝ :=
  ∫s in (0 : ℝ)..t, zeroTruncationSlope epsilon s

theorem contDiff_zeroTruncationSlope (epsilon : ℝ) :
    ContDiff ℝ ∞ (zeroTruncationSlope epsilon) := by
  unfold zeroTruncationSlope
  fun_prop

theorem hasDerivAt_zeroTruncation (epsilon t : ℝ) :
    HasDerivAt (zeroTruncation epsilon) (zeroTruncationSlope epsilon t) t := by
  have hc := (contDiff_zeroTruncationSlope epsilon).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt

theorem contDiff_zeroTruncation (epsilon : ℝ) : ContDiff ℝ ∞ (zeroTruncation epsilon) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t=>(hasDerivAt_zeroTruncation epsilon t).differentiableAt,?_⟩
  have heq : deriv (zeroTruncation epsilon)=zeroTruncationSlope epsilon :=
    funext fun t=>(hasDerivAt_zeroTruncation epsilon t).deriv
  rw [heq]
  exact contDiff_zeroTruncationSlope epsilon

theorem zeroTruncationSlope_bounds (epsilon t : ℝ) :
    0≤zeroTruncationSlope epsilon t ∧ zeroTruncationSlope epsilon t≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem zeroTruncationSlope_eq_zero {epsilon t : ℝ} (hepsilon : 0<epsilon)
    (ht : |t|≤epsilon) : zeroTruncationSlope epsilon t=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : t^2≤epsilon^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg t) hepsilon.le).mpr ht
  have hep : 0<epsilon^2 := sq_pos_of_pos hepsilon
  exact sub_nonpos.mpr ((div_le_one hep).mpr hsq)

theorem zeroTruncationSlope_eq_one {epsilon t : ℝ} (hepsilon : 0<epsilon)
    (ht : 2*epsilon≤|t|) : zeroTruncationSlope epsilon t=1 := by
  apply Real.smoothTransition.one_of_one_le
  have hep : 0<epsilon^2 := sq_pos_of_pos hepsilon
  have hsq : (2*epsilon)^2≤t^2 := by simpa only [sq_abs] using (sq_le_sq₀ (by positivity) (abs_nonneg t)).mpr ht
  have htwo : 2*epsilon^2≤t^2 := by nlinarith [sq_nonneg epsilon]
  have hdiv : 2≤t^2/epsilon^2 := (le_div_iff₀ hep).mpr htwo
  linarith

theorem zeroTruncationSlope_mono_parameter {epsilon delta : ℝ} (hepsilon : 0<epsilon)
    (hle : epsilon≤delta) (t : ℝ) :
    zeroTruncationSlope delta t≤zeroTruncationSlope epsilon t := by
  have hdelta : 0<delta := hepsilon.trans_le hle
  apply Real.smoothTransition.monotone
  have hsq : epsilon^2≤delta^2 := (sq_le_sq₀ hepsilon.le hdelta.le).mpr hle
  have hdiv : t^2/delta^2≤t^2/epsilon^2 :=
    div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hepsilon) hsq
  linarith

@[simp] theorem zeroTruncation_zero (epsilon : ℝ) : zeroTruncation epsilon 0=0 := by
  simp [zeroTruncation]

theorem zeroTruncation_eq_zero {epsilon t : ℝ} (hepsilon : 0<epsilon)
    (ht : |t|≤epsilon) : zeroTruncation epsilon t=0 := by
  rw [zeroTruncation]
  calc
    (∫s in (0 : ℝ)..t, zeroTruncationSlope epsilon s)=(∫s in (0 : ℝ)..t, (0 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hsabs : |s|≤|t| := by
        rcases mem_uIcc.mp hs with hs|hs
        · rw [abs_of_nonneg (by linarith : 0≤s),abs_of_nonneg (by linarith : 0≤t)]
          exact hs.2
        · rw [abs_of_nonpos (by linarith : s≤0),abs_of_nonpos (by linarith : t≤0)]
          linarith [hs.1]
      exact zeroTruncationSlope_eq_zero hepsilon (hsabs.trans ht)
    _=0 := intervalIntegral.integral_zero
#print axioms contDiff_zeroTruncationSlope
#print axioms hasDerivAt_zeroTruncation
#print axioms contDiff_zeroTruncation
#print axioms zeroTruncationSlope_bounds
#print axioms zeroTruncationSlope_eq_zero
#print axioms zeroTruncationSlope_eq_one
#print axioms zeroTruncationSlope_mono_parameter
#print axioms zeroTruncation_zero
#print axioms zeroTruncation_eq_zero

end Cantor.Operators

