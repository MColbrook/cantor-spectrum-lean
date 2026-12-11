module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinCoordinates
public import Mathlib.Topology.Piecewise

/-! # Actual compactification of a continuous compactly supported physical datum

The physical map w⁻¹-1 escapes to infinity at w=0. A continuous physical
datum that vanishes outside a bounded set therefore has the genuine
continuous compactified value zero at that point. The constructed datum
on the literal compact spectrum has the exact physical trace values.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter Metric Set
open Cantor.MainAssembly Cantor.InverseSpectral.DirectCauchy
open scoped Topology

def compactifiedPhysicalDatum (chi : ℂ → ℝ) : ℂ → ℝ :=
  Function.update (fun w : ℂ => chi (kelvinCoordinate w)) 0 0

theorem tendsto_physicalDatum_cobounded {chi : ℂ → ℝ} {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0) :
    Tendsto chi (cobounded ℂ) (𝓝 0) := by
  have heq : chi =ᶠ[cobounded ℂ] (fun _ => 0) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hz
    exact hout z hz
  exact tendsto_const_nhds.congr' heq.symm

theorem continuous_compactifiedPhysicalDatum {chi : ℂ → ℝ} (hc : Continuous chi) {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0) : Continuous (compactifiedPhysicalDatum chi) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w = 0
  · subst w
    exact continuousAt_update_same.mpr ((tendsto_physicalDatum_cobounded hout).comp tendsto_kelvinCoordinate_zero_cobounded)
  · apply (continuousAt_update_of_ne hw).mpr
    exact hc.continuousAt.comp ((continuousAt_inv₀ hw).sub_const 1)

@[simp] theorem compactifiedPhysicalDatum_zero (chi : ℂ → ℝ) : compactifiedPhysicalDatum chi 0 = 0 := by
  simp [compactifiedPhysicalDatum]

theorem compactifiedPhysicalDatum_range {chi : ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, chi z ∈ Icc 0 M) (w : ℂ) : compactifiedPhysicalDatum chi w ∈ Icc 0 M := by
  by_cases hw : w = 0
  · simpa only [hw, compactifiedPhysicalDatum_zero] using (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, hM⟩)
  · simpa only [compactifiedPhysicalDatum, Function.update_of_ne hw] using hb (kelvinCoordinate w)

def physicalCompactBoundaryDatum (E : Set ℝ) (chi : ℂ → ℝ) (hc : Continuous chi) {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0) : C(compactSpectrum E,ℝ) :=
  ⟨fun w => compactifiedPhysicalDatum chi (w.val : ℂ),
    (continuous_compactifiedPhysicalDatum hc hout).comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

theorem physicalCompactBoundaryDatum_trace {E : Set ℝ} (hmin : IsLeast E 0)
    (chi : ℂ → ℝ) (hc : Continuous chi) {R : ℝ} (hout : ∀ z : ℂ, R ≤ ‖z‖ → chi z = 0)
    {x : ℝ} (hx : x ∈ E) :
    physicalCompactBoundaryDatum E chi hc hout
      ⟨spectralCompactification x, Or.inr ⟨x,hx,rfl⟩⟩ = chi (x : ℂ) := by
  have hx1 : x+1 ≠ 0 := by have hx0 := hmin.2 hx; linarith
  have hw : (spectralCompactification x : ℂ) ≠ 0 := by
    change (((x+1)⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast inv_ne_zero hx1
  change compactifiedPhysicalDatum chi (spectralCompactification x : ℂ) = _
  rw [compactifiedPhysicalDatum, Function.update_of_ne hw, kelvinCoordinate_compactification]

#print axioms tendsto_physicalDatum_cobounded
#print axioms continuous_compactifiedPhysicalDatum
#print axioms compactifiedPhysicalDatum_zero
#print axioms compactifiedPhysicalDatum_range
#print axioms physicalCompactBoundaryDatum_trace

end Cantor.InverseSpectral.InfiniteAbel
