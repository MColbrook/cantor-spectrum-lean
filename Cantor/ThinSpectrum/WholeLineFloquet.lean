module

public import Cantor.ThinSpectrum.WholeLineSpectralInclusion
public import Cantor.ThinSpectrum.HyperbolicFloquet
public import Cantor.ThinSpectrum.GreenResolvent

/-!
# The genuine whole-line Floquet spectrum theorem

For every bounded continuous real periodic potential, the actual H²
Schrödinger spectrum is exactly the set where the actual real monodromy has
trace of absolute value at most two. The proof constructs both cutoff
approximate eigenvectors in the bands and a bounded two-sided Green inverse
outside them.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators
open scoped BoundedContinuousFunction

theorem hyperbolic_energy_not_mem_spectrum (V : ℝ →ᵇ ℝ) {E T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hhyper : 2 < |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1|) :
    E ∉ schrodingerSpectrum V := by
  obtain ⟨r,hr,u,v,hu,hv,_hu0,_hv0,hfu,hfv,hW⟩ :=
    exists_hyperbolic_floquet_pair V.continuous hper hhyper
  have hrnorm : 1 < ‖(r:ℂ)‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hr
  have hfv' : ∀ x, v (x+T)=(r:ℂ)⁻¹*v x := by
    intro x
    simpa only [Complex.ofReal_inv] using hfv x
  obtain ⟨K,c,hK,hc,hbound⟩ := exists_reciprocal_floquet_kernel_bounds hu hv hT hrnorm hfu hfv'
  obtain ⟨R,hR⟩ := exists_hillGreen_resolvent V hu hv hW hK hc hbound
  exact fun h => h ⟨R,hR⟩

theorem mem_schrodingerSpectrum_iff_abs_trace_le_two (V : ℝ →ᵇ ℝ) {E T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) :
    E ∈ schrodingerSpectrum V ↔
      |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1| ≤ 2 := by
  constructor
  · intro h
    by_contra hb
    exact hyperbolic_energy_not_mem_spectrum V hT hper (lt_of_not_ge hb) h
  · exact band_energy_mem_spectrum V hT hper

theorem schrodingerSpectrum_eq_floquet_bands (V : ℝ →ᵇ ℝ) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) :
    schrodingerSpectrum V = {E : ℝ |
      |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1| ≤ 2} := by
  ext E
  exact mem_schrodingerSpectrum_iff_abs_trace_le_two V hT hper

#print axioms hyperbolic_energy_not_mem_spectrum
#print axioms mem_schrodingerSpectrum_iff_abs_trace_le_two
#print axioms schrodingerSpectrum_eq_floquet_bands

end Cantor.ThinSpectrum
