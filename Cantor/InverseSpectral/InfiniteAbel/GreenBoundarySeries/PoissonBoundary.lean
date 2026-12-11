module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.PoissonSliceLimit
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Constructed Poisson formula for a logarithmic Green boundary datum

Positive vertical translates are genuinely bounded harmonic functions.
Their exact Poisson reproduction and the proved logarithmic dominated
convergence identify the original function with its real boundary datum.
There is no representing-measure, no-atom or boundary-formula premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

theorem poisson_eq_of_logarithmic_regular_part {u v : ℂ→ℝ} {p : ℝ}
    (huc : ContinuousOn u ({(p : ℂ)} : Set ℂ)ᶜ)
    (hH : HarmonicOnNhd u upperHalfPlaneSet) (hu0 : ∀z,0≤u z)
    (hv : Continuous v)
    (hreg : ∀z : ℂ,z≠(p : ℂ) → u z=v z-Real.log ‖z-(p : ℂ)‖)
    {R0 M : ℝ} (hext : ∀z : ℂ,R0≤‖z‖ → u z≤M)
    {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    u z=∫x : ℝ,upperHalfPlanePoissonKernel z x*u (x : ℂ) := by
  obtain ⟨C,R,hC,hR,hshift,hbound⟩ := exists_logarithmic_slice_bounds hv hreg hext
  have hrep (eps : ℝ) (heps : 0<eps) :
      u (z+(eps : ℂ)*I)=∫x : ℝ,upperHalfPlanePoissonKernel z x*u ((x : ℂ)+(eps : ℂ)*I) := by
    let T : ℂ→ℂ := fun w=>w+(eps : ℂ)*I
    have hTim (w : ℂ) : (T w).im=w.im+eps := by
      simp only [T,add_im,mul_I_im,ofReal_re]
    have hTp {w : ℂ} (hw : 0≤w.im) : T w∈({(p : ℂ)} : Set ℂ)ᶜ := by
      intro heq
      have hi := congrArg Complex.im (mem_singleton_iff.mp heq)
      rw [hTim,ofReal_im] at hi
      linarith
    have hc : ContinuousOn (fun w=>u (T w)) {w : ℂ|0≤w.im} :=
      huc.comp (by fun_prop) (fun w hw=>hTp hw)
    have hh : HarmonicOnNhd (fun w=>u (T w)) upperHalfPlaneSet := by
      intro w hw
      have hTw : T w∈upperHalfPlaneSet := by change 0<(T w).im;rw [hTim];linarith [show 0<w.im from hw]
      exact harmonicAt_comp_analyticAt (hH _ hTw) (analyticAt_id.add analyticAt_const)
    have hb (w : ℂ) (hw : 0≤w.im) : u (T w)≤C+|Real.log eps| :=
      hshift eps heps (T w) (by rw [hTim];linarith)
    exact bounded_nonnegative_harmonic_eq_poisson hc hh (fun w _=>hu0 (T w)) hb hz
  have hzp : z∈({(p : ℂ)} : Set ℂ)ᶜ := by
    intro heq
    have hi := congrArg Complex.im (mem_singleton_iff.mp heq)
    rw [ofReal_im] at hi
    exact (ne_of_gt hz) hi
  have hcz : ContinuousAt u z := (huc z hzp).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hzp)
  have hpath : Tendsto (fun eps : ℝ=>z+(eps : ℂ)*I) (𝓝[>] 0) (𝓝 z) := by
    have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).const_add z
    simpa only [ofReal_zero,zero_mul,add_zero] using h.mono_left nhdsWithin_le_nhds
  have hleft := hcz.tendsto.comp hpath
  have hright := tendsto_poisson_logarithmic_slices huc hu0 hC hR.le hbound hz
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (hrep eps heps).symm

#print axioms poisson_eq_of_logarithmic_regular_part

end Cantor.InverseSpectral.InfiniteAbel
