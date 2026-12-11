module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A strictly smaller power is uniformly dominated after positive damping

The actual negative-power limit supplies a tail threshold. Monotonicity
on the remaining compact interval supplies the finite constant. The
corollary bounds the literal positive part used in the Smirnov argument;
no boundedness of that positive part is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter Set
open scoped Topology

theorem exists_rpow_damping_bound {alpha beta epsilon : ℝ}
    (hbeta : 0<beta) (hba : beta<alpha) (hepsilon : 0<epsilon) :
    ∃C : ℝ,0≤C ∧ ∀x : ℝ,0≤x → x^beta≤epsilon*x^alpha+C := by
  have ht : Tendsto (fun x : ℝ => x^(beta-alpha)) atTop (𝓝 (0:ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hba)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hepsilon))
  let S : ℝ := max R 1
  have hS : 0<S := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨S^beta,Real.rpow_nonneg hS.le _,?_⟩
  intro x hx
  by_cases hxs : S≤x
  · have hxpos : 0<x := hS.trans_le hxs
    have htail : x^(beta-alpha)≤epsilon := (hR x ((le_max_left _ _).trans hxs)).le
    have hpow : 0≤x^alpha := Real.rpow_nonneg hx _
    calc
      x^beta=x^alpha*x^(beta-alpha) := by
        rw [←Real.rpow_add hxpos]
        congr 1
        ring
      _≤x^alpha*epsilon := mul_le_mul_of_nonneg_left htail hpow
      _≤epsilon*x^alpha+S^beta := by nlinarith [Real.rpow_nonneg hS.le beta]
  · have hsmall : x^beta≤S^beta := Real.rpow_le_rpow hx (le_of_not_ge hxs) hbeta.le
    have hprod : 0≤epsilon*x^alpha := mul_nonneg hepsilon.le (Real.rpow_nonneg hx _)
    linarith

theorem exists_uniform_damped_norm_power_bound {X : Type*} {S : Set X}
    {F : X→ℂ} {U H : X→ℝ} {alpha beta epsilon : ℝ}
    (hbeta : 0<beta) (hba : beta<alpha) (hepsilon : 0<epsilon)
    (hmajorant : ∀z∈S,‖F z‖^alpha≤U z) (hH : ∀z∈S,0≤H z) :
    ∃C : ℝ,0≤C ∧ ∀z∈S,max (‖F z‖^beta-H z-epsilon*U z) 0≤C := by
  obtain ⟨C,hC,hbound⟩ := exists_rpow_damping_bound hbeta hba hepsilon
  refine ⟨C,hC,?_⟩
  intro z hz
  have hd := hbound ‖F z‖ (norm_nonneg _)
  have hU := mul_le_mul_of_nonneg_left (hmajorant z hz) hepsilon.le
  apply max_le
  · linarith [hH z hz]
  · exact hC

#print axioms exists_rpow_damping_bound
#print axioms exists_uniform_damped_norm_power_bound

end Cantor.InverseSpectral.DirectCauchy
