module

public import Cantor.ThinSpectrum.ConjugacyIntegral
public import Cantor.ThinSpectrum.WholeLineFloquet

/-!
# Actual concatenations from a finite genuine resolvent cover

This intermediate theorem takes a finite family of actual periodic potentials
whose actual resolvent sets cover the chosen energy window. It constructs
actual uniformly close long-period potentials and proves exponential
conjugacy-integral growth throughout that window. Producing the input family
by genuine spectral gap opening remains a separate theorem.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Cantor.Operators
open scoped BoundedContinuousFunction

theorem exists_concatenations_of_resolvent_cover (V : ℝ →ᵇ ℝ) {ell : ℕ} (hell : 0 < ell)
    (W : Fin ell → ℝ →ᵇ ℝ) {T epsilon R : ℝ} (hT : 0 < T)
    (hepsilon : 0 < epsilon) (hR : 0 ≤ R)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hWper : ∀ j, Function.Periodic (W j : ℝ → ℝ) T)
    (hclose : ∀ j, ‖W j-V‖ < epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) :
    ∃ eta : ℝ, 2 < eta ∧ ∀ n : ℕ, ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) (blockPeriod ell n T) ∧ ‖U-V‖ < epsilon ∧
      (∀ x, |U x| ≤ ‖V‖+epsilon) ∧
      ∀ E∈Icc (-R) R, ∀ w : ℝ → ℂ,
        ∀ hw : TauCeti.IsHillSolution (fun x => -U x) (E:ℂ) w,
        0 < (hillSolutionPair hw).wronskian 0 →
        T*Real.exp ((n:ℝ)*Real.log (eta/2)) ≤
          ∫ x in 0..blockPeriod ell n T, hsNorm ((hillSolutionPair hw).conjugacy x)^2 := by
  have hKne : (Icc (-R) R).Nonempty := ⟨0,by constructor <;> linarith⟩
  have hpoint (E : ℝ) (hE : E∈Icc (-R) R) :
      ∃ j, 2 < |(realFundamental (W j) E T) 0 0+(realFundamental (W j) E T) 1 1| := by
    obtain ⟨j,hj⟩ := hcover E hE
    refine ⟨j,lt_of_not_ge (fun h => hj ?_)⟩
    exact (mem_schrodingerSpectrum_iff_abs_trace_le_two (W j) hT (hWper j)).mpr h
  obtain ⟨_F,eta,heta,hecover⟩ := exists_finite_uniform_trace_cover isCompact_Icc hKne
    (fun j E => realFundamental (W j) E T)
    (fun j => continuous_realFundamental_trace (W j).continuous T) hpoint
  refine ⟨eta,heta,fun n => ?_⟩
  obtain ⟨U,hUp,hUn,hUeq⟩ := exists_long_block_concatenation V hell W hT hepsilon hper hclose n
  refine ⟨U,hUp,hUn,?_,?_⟩
  · intro x
    calc
      |U x| = ‖U x‖ := (Real.norm_eq_abs (U x)).symm
      _ ≤ ‖U‖ := U.norm_coe_le_norm x
      _ ≤ ‖U-V‖+‖V‖ := by simpa only [sub_add_cancel] using norm_add_le (U-V) V
      _ ≤ ‖V‖+epsilon := by linarith
  · intro E hE w hw hwronskian
    obtain ⟨j,_hj,htrace⟩ := hecover E hE
    apply conjugacy_integral_lower_on_periodic_block U.continuous (W j).continuous hT
      (hWper j) heta htrace n (by simpa only [blockEnd] using hUeq j) _ _ hw hwronskian
    · have hleft := block_layout_left n j.val hT
      linarith
    · have hright := block_layout_right n hT j
      dsimp only [blockEnd] at hright
      linarith

#print axioms exists_concatenations_of_resolvent_cover

end Cantor.ThinSpectrum
