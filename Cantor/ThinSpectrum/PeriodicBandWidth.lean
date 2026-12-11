module

public import Cantor.ThinSpectrum.ConcatenationGrowth
public import Cantor.ThinSpectrum.IDS.BandLength

/-!
# Actual exponential band width of constructed periodic potentials

This joins the actual concatenation, actual conjugacy integral, actual phase
variation identity and real mean-value theorem. The sole unconstructed input
here is explicitly the finite family giving a genuine resolvent cover.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem exists_exponentially_narrow_concatenations (V : ℝ →ᵇ ℝ) {ell : ℕ} (hell : 0 < ell)
    (W : Fin ell → ℝ →ᵇ ℝ) {T epsilon R : ℝ} (hT : 0 < T)
    (hepsilon : 0 < epsilon) (hR : 0 ≤ R)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hWper : ∀ j, Function.Periodic (W j : ℝ → ℝ) T)
    (hclose : ∀ j, ‖W j-V‖ < epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) (blockPeriod ell n T) ∧ ‖U-V‖ < epsilon ∧
      (∀ x, |U x| ≤ ‖V‖+epsilon) ∧
      ∀ a b : ℝ, a<b → Ioo a b⊆Icc (-R) R →
        (∀ E∈Ioo a b, |discriminant U (blockPeriod ell n T) E|<2) →
        b-a ≤ (2*Real.pi*(1+R+(‖V‖+epsilon))/T)*Real.exp (-(n:ℝ)*c) := by
  obtain ⟨eta,heta,hconcat⟩ := exists_concatenations_of_resolvent_cover V hell W hT
    hepsilon hR hper hWper hclose hcover
  let c := Real.log (eta/2)
  have hc : 0 < c := Real.log_pos (by linarith)
  refine ⟨c,hc,fun n => ?_⟩
  obtain ⟨U,hUp,hUn,hUb,hUg⟩ := hconcat n
  let L := blockPeriod ell n T
  let C := 1+R+(‖V‖+epsilon)
  have hL : 0 < L := mul_pos (by exact_mod_cast hell) (blockWidth_pos n hT)
  have hC : 0 < C := by dsimp [C]; positivity
  let A := T*Real.exp ((n:ℝ)*c)/(2*Real.pi*L*C)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨U,hUp,hUn,hUb,fun a b hab hwindow helliptic => ?_⟩
  have hDensity (E : ℝ) (hE : E∈Ioo a b) : A ≤ phaseDensity U L E := by
    have hEi := hwindow hE
    have hEabs : |E| ≤ R := abs_le.mpr hEi
    obtain ⟨w,hw,_hw0,rho,hrho,hfloquet,hWr⟩ :=
      exists_positive_floquet_solution U.continuous hUp (helliptic E hE)
    have hi := hUg E hEi w hw hWr
    have hp := phaseDensity_conjugacy_lower U.continuous hw hfloquet hrho hWr hL
      (helliptic E hE) hEabs (fun x _ => hUb x)
    exact (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ 2*Real.pi*L*C)).trans hp
  have hlength := band_length_le_of_phaseDensity_lower U.continuous hL hab hA helliptic hDensity
  have heq : 1/(L*A)=(2*Real.pi*C/T)*Real.exp (-(n:ℝ)*c) := by
    dsimp only [A]
    rw [show -(n:ℝ)*c=-((n:ℝ)*c) by ring,Real.exp_neg]
    field_simp
  simpa only [heq,C] using hlength

#print axioms exists_exponentially_narrow_concatenations

end Cantor.ThinSpectrum
