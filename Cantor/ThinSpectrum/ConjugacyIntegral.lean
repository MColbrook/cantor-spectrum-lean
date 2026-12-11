module

public import Cantor.ThinSpectrum.BlockGrowth
public import Cantor.ThinSpectrum.BlockConcatenation

/-!
# Actual exponential lower bounds for the conjugacy integral

The sum of the two squared conjugacy norms dominates twice the transfer norm.
Integrating over one complete cell and comparing each translated interval with
the full period gives the exponential integral bound directly. No measurable
selection of a larger conjugacy is required.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory

theorem integral_lower_of_two_shifted_sum {f : ℝ → ℝ} (hfc : Continuous f)
    (hfn : ∀ x, 0 ≤ f x) {T L a b M : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haL : a+T≤L) (hbL : b+T≤L)
    (hbound : ∀ r∈Icc 0 T, 2*M ≤ f (a+r)+f (b+r)) :
    T*M ≤ ∫ x in 0..L, f x := by
  have hfa : IntervalIntegrable (fun r => f (a+r)) volume 0 T :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hfb : IntervalIntegrable (fun r => f (b+r)) volume 0 T :=
    (hfc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hT intervalIntegrable_const (hfa.add hfb) hbound
  rw [intervalIntegral.integral_add hfa hfb,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_add_left] at hm
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_zero] at hm
  have hia := intervalIntegral.integral_mono_interval (μ := volume) ha (le_add_of_nonneg_right hT) haL
    (Filter.Eventually.of_forall hfn) (hfc.intervalIntegrable (0:ℝ) L)
  have hib := intervalIntegral.integral_mono_interval (μ := volume) hb (le_add_of_nonneg_right hT) hbL
    (Filter.Eventually.of_forall hfn) (hfc.intervalIntegrable (0:ℝ) L)
  linarith

theorem conjugacy_integral_lower_on_periodic_block {U W : ℝ → ℝ}
    (hU : Continuous U) (hW : Continuous W) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic W T) {E eta base L : ℝ} (heta : 2 < eta)
    (htrace : eta ≤ |(realFundamental W E T) 0 0+(realFundamental W E T) 1 1|)
    (n : ℕ) (heq : EqOn U W (Icc base (base+((n:ℝ)+1)*T)))
    (hbase : 0 ≤ base) (hblock : base+((n:ℝ)+1)*T≤L)
    {w : ℝ → ℂ} (hw : TauCeti.IsHillSolution (fun x => -U x) (E:ℂ) w)
    (hwronskian : 0 < (hillSolutionPair hw).wronskian 0) :
    T*Real.exp ((n:ℝ)*Real.log (eta/2)) ≤
      ∫ x in 0..L, hsNorm ((hillSolutionPair hw).conjugacy x)^2 := by
  let p := hillSolutionPair hw
  let f := fun x => hsNorm (p.conjugacy x)^2
  have hfc : Continuous f := by
    dsimp only [f]
    simp_rw [p.hsNorm_conjugacy_sq hwronskian]
    exact (p.continuous_mass.add p.continuous_energy).div_const _
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  apply integral_lower_of_two_shifted_sum hfc (fun x => sq_nonneg _) hT.le
    (a := base+(n:ℝ)*T) (b := base)
  · nlinarith
  · exact hbase
  · nlinarith
  · nlinarith
  · intro r hr
    have hgrowth := transfer_growth_on_periodic_block hU hW hT.le hper heta htrace n heq hr
    have hsum := conjugacy_sum_sq_lower_of_transfer_growth hU hw hwronskian hgrowth
    simpa only [f,p,add_assoc,add_comm,add_left_comm] using hsum

#print axioms integral_lower_of_two_shifted_sum
#print axioms conjugacy_integral_lower_on_periodic_block

end Cantor.ThinSpectrum
