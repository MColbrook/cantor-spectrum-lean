module

public import Cantor.InverseSpectral.InfiniteAbel.GreenZeroFactor
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenLog
public import Mathlib.Analysis.Complex.AbsMax

/-! # Actual equal-modulus Green branches differ by a unit constant

The maximum-modulus principle proves rigidity on the actual connected
overlap. It can therefore identify a constructed local Green zero factor
with the actual normalized slit-plane branch, rather than merely matching
their moduli.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem eq_unit_mul_of_analytic_equal_norm {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : U.Nonempty) {f g : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀z∈U,g z≠0) (hnorm : ∀z∈U,‖f z‖=‖g z‖) :
    ∃c : ℂ,‖c‖=1 ∧ ∀z∈U,f z=c*g z := by
  obtain ⟨z0,hz0⟩ := hne
  let q : ℂ→ℂ := fun z=>f z/g z
  have hq : DifferentiableOn ℂ q U := hf.div hg hg0
  have hqnorm : ∀z∈U,‖q z‖=1 := by
    intro z hz
    change ‖f z/g z‖=1
    rw [norm_div,hnorm z hz,div_self (norm_ne_zero_iff.mpr (hg0 z hz))]
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc hU hq hz0
    (fun z hz=>by change ‖q z‖≤‖q z0‖;rw [hqnorm z hz,hqnorm z0 hz0])
  refine ⟨q z0,hqnorm z0 hz0,fun z hz=>?_⟩
  exact (div_eq_iff (hg0 z hz)).mp (heq hz)

#print axioms eq_unit_mul_of_analytic_equal_norm

end Cantor.InverseSpectral.InfiniteAbel
