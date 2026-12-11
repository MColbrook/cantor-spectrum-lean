module

public import Cantor.ThinSpectrum.Minimum

/-!
# Actual spectra of uniform potential limits

Uniform convergence is convergence in the actual bounded-continuous-function
norm. The only set convergence inputs are ordinary local approximation of
points of the target and eventual exclusion of a neighborhood of each point
outside it. Genuine self-adjoint Schrödinger spectral stability proves the
result; no spectrum is assigned to the limit by a supplied operator field.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter Metric Set
open Cantor.ThinSpectrum
open scoped BoundedContinuousFunction Topology

theorem schrodingerSpectrum_eq_of_uniform_limit
    (V : ℝ →ᵇ ℝ) (W : ℕ → ℝ →ᵇ ℝ) (S : ℕ → Set ℝ) (E : Set ℝ)
    (hlim : Tendsto W atTop (𝓝 V))
    (hident : ∀ n, schrodingerSpectrum (W n)=S n)
    (happrox : ∀ x∈E, ∀ r>0, ∀ᶠ n in atTop, ∃ y∈S n, |y-x|<r)
    (hexclude : ∀ x∉E, ∃ r>0,
      ∀ᶠ n in atTop, Disjoint (Ioo (x-r) (x+r)) (S n)) :
    schrodingerSpectrum V=E := by
  have hnorm (r : ℝ) (hr : 0<r) : ∀ᶠ n in atTop, ‖W n-V‖<r := by
    simpa only [mem_ball,dist_eq_norm] using hlim.eventually (ball_mem_nhds V hr)
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxE
    obtain ⟨r,hr,havoid⟩ := hexclude x hxE
    obtain ⟨n,hn,havoidn⟩ := (hnorm r hr |>.and havoid).exists
    obtain ⟨y,hy,hyx⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt V (W n) hx
      (by rwa [norm_sub_rev])
    have hyI : y∈Ioo (x-r) (x+r) := by
      constructor <;> linarith [(abs_lt.mp hyx).1,(abs_lt.mp hyx).2]
    exact Set.disjoint_left.mp havoidn hyI (hident n ▸ hy)
  · intro x hx
    rw [← (isClosed_schrodingerSpectrum V).closure_eq,Metric.mem_closure_iff]
    intro r hr
    have hr2 : 0<r/2 := by linarith
    obtain ⟨n,hn,⟨y,hy,hyx⟩⟩ := (hnorm (r/2) hr2 |>.and (happrox x hx (r/2) hr2)).exists
    obtain ⟨z,hz,hzy⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt (W n) V
      (hident n ▸ hy) hn
    have hzx : |z-x|<r := (abs_sub_le z y x).trans_lt (by linarith)
    exact ⟨z,hz,by simpa only [Real.dist_eq,abs_sub_comm] using hzx⟩

end Cantor.Operators

#print axioms Cantor.Operators.schrodingerSpectrum_eq_of_uniform_limit
