module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.BoundaryIntegral
public import Mathlib.Topology.Order.Compact

/-! # Actual cone domination implies a lower boundary-integral bound

The cone bound is required only almost everywhere for the actual point
measure. Every point in the selected carrier ball lies in aperture three
of the same actual upper point. Compactness supplies a genuine closest
carrier point, with its distance bounded using the actual carrier zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary

theorem cauchy_power_boundary_integral_lower {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (rho : Measure ℝ) {c x r eta beta : ℝ} (hr : 0<r) (hr2 : r≤2)
    (hxc : |x-c|≤r) (hvol : eta*r≤volume.real (K∩ball c r))
    (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K ((x:ℂ)+(r:ℂ)*I) mu)
    {g : K→ℝ} (hg : Integrable g mu) (hg0 : ∀t,0≤g t)
    (hcone : ∀ᵐt∂mu,∀z : ℂ,0<z.im → z.im≤2 → |z.re-t.val|≤3*z.im →
      ‖resolventTransform rho z‖^beta≤g t) :
    eta/(5*Real.pi)*‖resolventTransform rho ((x:ℂ)+(r:ℂ)*I)‖^beta≤∫t,g t∂mu := by
  apply boundary_integral_lower_of_near_carrier_ball_ae hK hpositive hr hxc hvol mu hmu
    hg hg0 (Real.rpow_nonneg (norm_nonneg _) _)
  filter_upwards [hcone] with t ht htball
  have htc : |t.val-c|<r := by simpa only [mem_ball,Real.dist_eq] using htball
  have hdist : |x-t.val|≤3*r := by
    calc
      |x-t.val|=|(x-c)+(c-t.val)| := by congr 1;ring
      _≤|x-c|+|c-t.val| := abs_add_le _ _
      _≤3*r := by rw [abs_sub_comm c t.val];linarith
  apply ht ((x:ℂ)+(r:ℂ)*I)
  · simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using hr
  · simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using hr2
  · simpa only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
      add_im,mul_I_im,zero_add] using hdist

theorem exists_closest_unit_carrier_point {K : Set ℝ} (hK : IsCompact K) (h0 : 0∈K)
    {x : ℝ} (hx : |x|≤2) :
    ∃c∈K,|x-c|≤2 ∧ ∀t∈K,|x-c|≤|t-x| := by
  obtain ⟨c,hc,hmin⟩ := hK.exists_isMinOn ⟨0,h0⟩
    (show ContinuousOn (fun t : ℝ => |x-t|) K by fun_prop)
  refine ⟨c,hc,?_,?_⟩
  · have h := hmin h0
    change |x-c|≤|x-0| at h
    have h' : |x-c|≤|x| := by simpa only [sub_zero] using! h
    exact h'.trans hx
  · intro t ht
    have h := hmin ht
    change |x-c|≤|x-t| at h
    simpa only [abs_sub_comm x t] using! h

#print axioms cauchy_power_boundary_integral_lower
#print axioms exists_closest_unit_carrier_point

end Cantor.InverseSpectral.DirectCauchy
