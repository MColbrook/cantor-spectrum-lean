module

public import Cantor.InverseSpectral.Comb.Symmetric.PickLiftConvergence
public import Cantor.InverseSpectral.Comb.FiniteEndpointLocalization
public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartinBounds

/-! # Actual vertical Pick comparison controls the full finite Martin function

Continuity passes the genuine first-quadrant vertical order to its closed
quadrant. The continuous folded spectral root then provides a uniform
positive-height majorant for the actual finite Martin function, including
at real carrier points and at the origin.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_vertical_closed_order {x y v : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hyv : y≤v) :
    (D.finitePickLift ((x:ℂ)+I*(y:ℂ))).im≤
      (D.finitePickLift ((x:ℂ)+I*(v:ℂ))).im := by
  have hv : 0≤v := hy.trans hyv
  have hlim (a : ℝ) (ha : 0≤a) :
      Tendsto (fun t : ℝ => D.finitePickLift (((x+t:ℝ):ℂ)+I*((a+t:ℝ):ℂ)))
        (𝓝[>] 0) (𝓝 (D.finitePickLift ((x:ℂ)+I*(a:ℂ)))) := by
    have hT : Tendsto (fun t : ℝ => (((x+t:ℝ):ℂ)+I*((a+t:ℝ):ℂ)))
        (𝓝[>] 0) (𝓝[{z : ℂ|0≤z.im}] ((x:ℂ)+I*(a:ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have hc : Continuous (fun t : ℝ => (((x+t:ℝ):ℂ)+I*((a+t:ℝ):ℂ))) := by fun_prop
        simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0<t := ht
        change 0≤((((x+t:ℝ):ℂ)+I*((a+t:ℝ):ℂ))).im
        simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
          Complex.ofReal_re,zero_mul,one_mul,zero_add]
        linarith
    exact (D.continuousOn_finitePickLift_closed _ (by simpa using ha)).tendsto.comp hT
  apply le_of_tendsto_of_tendsto (hlim y hy).im (hlim v hv).im
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0<t := ht
  exact D.monotoneOn_verticalPickImag (x:=x+t) (by linarith)
    (show y+t∈Ioi (0:ℝ) by change 0<y+t;linarith)
    (show v+t∈Ioi (0:ℝ) by change 0<v+t;linarith) (by linarith)

theorem finitePickLift_im_le_vertical_shift {w : ℂ} (hr : 0≤w.re) (hi : 0≤w.im)
    {eta : ℝ} (heta : 0≤eta) :
    (D.finitePickLift w).im≤(D.finitePickLift (w+(eta:ℂ)*I)).im := by
  have h := D.finitePickLift_vertical_closed_order hr hi (le_add_of_nonneg_right heta)
  have hleft : (w.re:ℂ)+I*(w.im:ℂ)=w := by simpa only [mul_comm] using Complex.re_add_im w
  have hright : (w.re:ℂ)+I*((w.im+eta:ℝ):ℂ)=w+(eta:ℂ)*I := by
    rw [Complex.ofReal_add,mul_add,←add_assoc,hleft,mul_comm I (eta:ℂ)]
  rwa [hleft,hright] at h

#print axioms finitePickLift_vertical_closed_order
#print axioms finitePickLift_im_le_vertical_shift

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def martinRoot (z : ℂ) : ℂ := closedUpperSpectralRoot (upperFold z)

theorem continuous_martinRoot : Continuous martinRoot :=
  continuous_closedUpperSpectralRoot.comp continuous_upperFold

theorem martinRoot_re_im_nonneg (z : ℂ) : 0≤(martinRoot z).re ∧ 0≤(martinRoot z).im := by
  simp only [martinRoot,closedUpperSpectralRoot,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.add_im,
    Complex.mul_I_im,zero_add]
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩

theorem martinRoot_sq (z : ℂ) : (martinRoot z)^2=upperFold z := by
  by_cases hz : upperFold z=0
  · simp only [martinRoot,hz,closedUpperSpectralRoot_zero,zero_pow (by decide : 2≠0)]
  · rw [martinRoot,closedUpperSpectralRoot_eq_spectralPrincipalRoot (upperFold_im_nonneg z) hz]
    exact spectralPrincipalRoot_sq hz

theorem finiteMartin_eq_pick_martinRoot {N : ℕ} (D : FiniteGapData N) (z : ℂ) :
    D.finiteMartin z=(D.finitePickLift (martinRoot z)).im := by
  rw [D.finitePickLift_of_re_nonneg (martinRoot_re_im_nonneg z).1,martinRoot_sq]
  rfl

theorem finiteMartin_le_shifted_pick {N : ℕ} (D : FiniteGapData N) (z : ℂ)
    {eta : ℝ} (heta : 0≤eta) :
    D.finiteMartin z≤(D.finitePickLift (martinRoot z+(eta:ℂ)*I)).im := by
  rw [finiteMartin_eq_pick_martinRoot]
  exact D.finitePickLift_im_le_vertical_shift (martinRoot_re_im_nonneg z).1
    (martinRoot_re_im_nonneg z).2 heta

#print axioms continuous_martinRoot
#print axioms martinRoot_re_im_nonneg
#print axioms martinRoot_sq
#print axioms finiteMartin_eq_pick_martinRoot
#print axioms finiteMartin_le_shifted_pick

end Cantor.InverseSpectral.Comb
