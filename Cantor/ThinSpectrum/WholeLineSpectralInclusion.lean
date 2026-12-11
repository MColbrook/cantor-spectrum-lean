module

public import Cantor.ThinSpectrum.FloquetSpectrumInclusion
public import Cantor.Operators.PeriodicMonodromy

/-!
# Every actual Floquet band energy is in the genuine whole-line spectrum

The elliptic interior uses the constructed positive-Wronskian Floquet solution.
At trace ±2, the checked canonical Cauchy-data multiplier theorem supplies a
nonzero periodic or antiperiodic solution. The actual cutoff/resolvent argument
therefore includes the band endpoints as well.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators
open scoped BoundedContinuousFunction

theorem band_energy_mem_spectrum (V : ℝ →ᵇ ℝ) {E T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hband : |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1| ≤ 2) :
    E ∈ schrodingerSpectrum V := by
  rcases hband.eq_or_lt with hedge | hinterior
  · let s := (realFundamental V E T) 0 0+(realFundamental V E T) 1 1
    have hsabs : |s|=2 := hedge
    have hex : ∃ r : ℝ, r^2=1 ∧ s=2*r := by
      by_cases hs : 0 ≤ s
      · refine ⟨1,by norm_num,?_⟩
        rw [abs_of_nonneg hs] at hsabs
        simpa using hsabs
      · refine ⟨-1,by norm_num,?_⟩
        rw [abs_of_neg (lt_of_not_ge hs)] at hsabs
        linarith
    obtain ⟨r,hr,hsr⟩ := hex
    obtain ⟨w,hw,hw0,hfloquet⟩ :=
      (trace_eq_edge_iff_hillMultiplier V.continuous hper E r hr).mp hsr
    have hw' : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w := by simpa using! hw
    apply unit_floquet_solution_mem_spectrum V hw' hT hw0 hfloquet
    simpa using hr
  · exact elliptic_energy_mem_spectrum V hT hper hinterior

#print axioms band_energy_mem_spectrum

end Cantor.ThinSpectrum
