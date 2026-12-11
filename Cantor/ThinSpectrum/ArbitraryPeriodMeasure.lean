module

public import Cantor.ThinSpectrum.ArbitraryPeriodGrowth
public import Cantor.ThinSpectrum.PeriodicApproximation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Actual spectral measure bound for prescribed-period concatenations -/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Cantor.Operators
open scoped BoundedContinuousFunction BigOperators

theorem volume_le_of_equal_length_cover {A : Set ℝ} (S : Finset ℝ) {delta : ℝ}
    (hdelta : 0≤delta) (hcover : ∀ x∈A, ∃ a∈S, x∈Icc a (a+delta)) :
    volume A≤ENNReal.ofReal ((S.card:ℝ)*delta) := by
  classical
  calc
    volume A≤volume (⋃ a∈S, Icc a (a+delta)) := measure_mono (by
      intro x hx
      obtain ⟨a,ha,hxa⟩ := hcover x hx
      exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hxa⟩⟩)
    _≤∑ a∈S, volume (Icc a (a+delta)) := measure_biUnion_finset_le _ _
    _=ENNReal.ofReal ((S.card:ℝ)*delta) := by
      simp [Real.volume_Icc,Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul]

def bandMeasurePrefactor (V : ℝ→ᵇℝ) (T R epsilon : ℝ) : ℝ :=
  spectralCoverCoefficient V R epsilon*(2*Real.pi*(1+R+(‖V‖+epsilon))/T)

theorem bandMeasurePrefactor_pos (V : ℝ→ᵇℝ) {T R epsilon : ℝ}
    (hT : 0<T) (hR : 0≤R) (hepsilon : 0<epsilon) :
    0<bandMeasurePrefactor V T R epsilon := by
  unfold bandMeasurePrefactor
  apply mul_pos (spectralCoverCoefficient_pos V R epsilon)
  positivity

theorem exists_prescribed_period_measure_concatenations (V : ℝ→ᵇℝ) {ell : ℕ} (hell : 0<ell)
    (W : Fin ell→ℝ→ᵇℝ) {T epsilon R : ℝ} (hT : 0<T) (hepsilon : 0<epsilon) (hR : 0≤R)
    (hWper : ∀ j, Function.Periodic (W j:ℝ→ℝ) T) (hclose : ∀ j, ‖W j-V‖<epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (L : ℝ), 1≤L →
      Function.Periodic (V:ℝ→ℝ) L → blockPeriod ell n T≤L →
      ∃ U : ℝ→ᵇℝ, Function.Periodic (U:ℝ→ℝ) L ∧ ‖U-V‖<epsilon ∧
        volume (schrodingerSpectrum U∩Icc (-R) R)≤
          ENNReal.ofReal (bandMeasurePrefactor V T R epsilon*L*Real.exp (-(n:ℝ)*c)) := by
  obtain ⟨c,hc,hconcat⟩ := exists_prescribed_period_narrow_concatenations V hell W hT
    hepsilon hR hWper hclose hcover
  refine ⟨c,hc,?_⟩
  intro n L hL1 hperL hfits
  obtain ⟨U,hUp,hUn,hUb,hWidth⟩ := hconcat n L hperL hfits
  have hL : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL1
  let delta := (2*Real.pi*(1+R+(‖V‖+epsilon))/T)*Real.exp (-(n:ℝ)*c)
  have hdelta : 0≤delta := by dsimp [delta];positivity
  obtain ⟨S,hScard,hScover⟩ := BandCount.exists_spectral_interval_cover U hL hUp hR hdelta hWidth
  have hnorm : ‖U‖≤‖V‖+epsilon :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun x => by
      simpa only [Real.norm_eq_abs] using hUb x)
  have hsqrt : Real.sqrt (R+‖U‖)≤Real.sqrt (R+(‖V‖+epsilon)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcard : (S.card:ℝ)≤spectralCoverCoefficient V R epsilon*L := by
    have hcoeff : 0≤(2*L)/Real.pi := by positivity
    have hbound := hScard.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt hcoeff))
    unfold spectralCoverCoefficient
    have heq : ((2*L)/Real.pi)*Real.sqrt (R+(‖V‖+epsilon))=
        ((2/Real.pi)*Real.sqrt (R+(‖V‖+epsilon)))*L := by ring
    rw [heq] at hbound
    nlinarith
  refine ⟨U,hUp,hUn,(volume_le_of_equal_length_cover S hdelta hScover).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  calc
    (S.card:ℝ)*delta≤(spectralCoverCoefficient V R epsilon*L)*delta :=
      mul_le_mul_of_nonneg_right hcard hdelta
    _=bandMeasurePrefactor V T R epsilon*L*Real.exp (-(n:ℝ)*c) := by
      dsimp [delta,bandMeasurePrefactor]
      ring

#print axioms volume_le_of_equal_length_cover
#print axioms bandMeasurePrefactor_pos
#print axioms exists_prescribed_period_measure_concatenations

end Cantor.ThinSpectrum
