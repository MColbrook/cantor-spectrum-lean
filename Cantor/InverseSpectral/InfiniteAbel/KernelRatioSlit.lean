module

public import Cantor.InverseSpectral.InfiniteAbel.NodeGreenTotalJump
public import Cantor.InverseSpectral.InfiniteAbel.AbelCharacterPhase

/-! # Exact cancellation of the source ratio's slit jump

This supporting lemma combines full rational-log limits with the
constructed full Green-log limits. Literal equality of the actual Abel
coordinates cancels the exact combined half-winding phase. The common
nonzero ratio limit is constructed on both sides. A separate actual
Cauchy-quotient theorem discharges the rational-log input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceKernelBranch_ratio_eq_exp_log_difference (theta psi : Divisors ℕ) (z : ℂ) :
    d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z=
      Complex.exp ((d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z+
        d.nodeGreenLog hE hmin hU psi z-d.nodeGreenLog hE hmin hU theta z)/2) := by
  unfold sourceKernelBranch sourceKernelLog
  rw [←Complex.exp_sub]
  congr 1
  ring

theorem source_ratio_matching_limits_of_rational_half_jump
    (theta psi : Divisors ℕ) (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (htheta : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)≠r)
    (hpsi : gapNode (d.enumeration k).left (d.enumeration k).right (psi k)≠r)
    (heq : d.originalAbelMap hE hmin hU psi k=d.originalAbelMap hE hmin hU theta k)
    {aR bR : ℂ}
    (hRU : Tendsto (fun z=>d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
      (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 aR))
    (hRD : Tendsto (fun z=>d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
      (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 bR))
    (hRjump : Complex.exp ((bR-aR)/2)=Complex.exp (Real.pi*I*
      (((if gapNode (d.enumeration k).left (d.enumeration k).right (psi k)<r then (1 : ℝ) else 0)-
        (if gapNode (d.enumeration k).left (d.enumeration k).right (theta k)<r then (1 : ℝ) else 0) : ℝ) : ℂ))) :
    ∃v : ℂ,v≠0 ∧
      Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
        (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 v) ∧
      Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
        (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 v) := by
  obtain ⟨aT,bT,hTU,hTD,hTjump⟩ := d.exists_actual_nodeGreenLog_half_jump hE hmin hU theta k hr htheta
  obtain ⟨aP,bP,hPU,hPD,hPjump⟩ := d.exists_actual_nodeGreenLog_half_jump hE hmin hU psi k hr hpsi
  let a : ℂ := (aR+aP-aT)/2
  let b : ℂ := (bR+bP-bT)/2
  have hUlim : Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
      (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 (Complex.exp a)) := by
    simp_rw [d.sourceKernelBranch_ratio_eq_exp_log_difference hE hmin hU theta psi]
    exact Complex.continuous_exp.continuousAt.tendsto.comp (((hRU.add hPU).sub hTU).div_const 2)
  have hDlim : Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
      (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 (Complex.exp b)) := by
    simp_rw [d.sourceKernelBranch_ratio_eq_exp_log_difference hE hmin hU theta psi]
    exact Complex.continuous_exp.continuousAt.tendsto.comp (((hRD.add hPD).sub hTD).div_const 2)
  have hGreen : ((bP-aP)-(bT-aT))/2=2*Real.pi*I*
      (((∑'j,d.nodeGreenHalfPeriod hE hmin hU psi k r j)-
        (∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j) : ℝ) : ℂ) := by
    rw [ofReal_sub]
    linear_combination hPjump-hTjump
  have hdiff : b=a+(bR-aR)/2+((bP-aP)-(bT-aT))/2 := by dsimp only [a,b];ring
  have hexp : Complex.exp b=Complex.exp a := by
    rw [hdiff,Complex.exp_add,Complex.exp_add,hRjump,hGreen,mul_assoc,
      ←Complex.exp_add]
    rw [d.actual_abel_equal_half_period_phase hE hmin hU theta psi k hr heq,mul_one]
  exact ⟨Complex.exp a,Complex.exp_ne_zero _,hUlim,hexp ▸ hDlim⟩

#print axioms sourceKernelBranch_ratio_eq_exp_log_difference
#print axioms source_ratio_matching_limits_of_rational_half_jump

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
