module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.BoundaryComparison
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Null exceptional carrier sets for bounded subharmonic functions

The inputs describe literal harmonic extensions of open indicators and
their domination by one finite boundary measure. Outer regularity gives
open supersets of a null set of arbitrarily small measure. The preceding
bounded-domain comparison removes the outer boundary through the actual
Green growth. No condition on u at infinity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem bounded_subharmonic_le_zero_of_null_carrier_exception
    {K N : Set ℝ} (hK : IsClosed K) (rho : Measure ℝ)
    [IsFiniteMeasure rho] [rho.OuterRegular]
    (H : Set ℝ → ℂ → ℝ)
    (hH : ∀O,IsOpen O → HarmonicOnNhd (H O) (realCarrier K)ᶜ)
    (hH0 : ∀O,IsOpen O → ∀z∈(realCarrier K)ᶜ,0≤H O z)
    (hHtrace : ∀O,IsOpen O → ∀x∈K,x∈O →
      Tendsto (H O) (𝓝[(realCarrier K)ᶜ] (x:ℂ)) (𝓝 1))
    (hdom : ∀p∈(realCarrier K)ᶜ,∃C : ℝ,0≤C ∧
      ∀O,IsOpen O → H O p≤C*rho.real O)
    {g : ℂ → ℝ} (hgc : Continuous g) (hgh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hg0 : ∀z,0≤g z) (hgGrowth : Tendsto g (cobounded ℂ) atTop)
    {u : ℂ → ℝ} {M : ℝ}
    (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (hnull : rho N=0)
    (hgood : ∀x∈K,x∉N → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier K)ᶜ] (x:ℂ),u z≤e) :
    ∀p∈(realCarrier K)ᶜ,u p≤0 := by
  intro p hp
  let B : ℝ := max M 0
  have hB : 0≤B := le_max_right _ _
  have hubB : ∀z∈(realCarrier K)ᶜ,u z≤B :=
    fun z hz => (hub z hz).trans (le_max_left _ _)
  obtain ⟨C,hC,hCp⟩ := hdom p hp
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  have hden : 0<B*C+1 := by positivity
  have ht : 0<epsilon/(B*C+1) := div_pos hepsilon hden
  obtain ⟨O,hNO,hO,hsmall⟩ := N.exists_isOpen_lt_of_lt (μ:=rho)
    (ENNReal.ofReal (epsilon/(B*C+1))) (by simpa only [hnull] using ENNReal.ofReal_pos.mpr ht)
  have hsmallR : rho.real O<epsilon/(B*C+1) := by
    have ht' := (ENNReal.toReal_lt_toReal (measure_ne_top rho O) ENNReal.ofReal_ne_top).mpr hsmall
    simpa only [Measure.real,ENNReal.toReal_ofReal ht.le] using ht'
  have hcompare := bounded_subharmonic_le_exception_harmonic hK hB hu hubB
    (hH O hO) (hH0 O hO) hgc hgh hg0 hgGrowth
    (fun x hx hxN => hHtrace O hO x hx (hNO hxN)) hgood p hp
  have hdomp := mul_le_mul_of_nonneg_left (hCp O hO) hB
  have hmass : (B*C)*rho.real O≤(B*C+1)*rho.real O := by
    have hn : 0≤rho.real O := measureReal_nonneg
    nlinarith
  have hlast : (B*C+1)*rho.real O<epsilon := by
    have hh := (lt_div_iff₀ hden).mp hsmallR
    simpa only [mul_comm] using hh
  simp only [zero_add]
  calc
    u p≤B*H O p := hcompare
    _≤(B*C)*rho.real O := by simpa only [mul_assoc] using hdomp
    _≤(B*C+1)*rho.real O := hmass
    _≤epsilon := hlast.le

#print axioms bounded_subharmonic_le_zero_of_null_carrier_exception

end Cantor.InverseSpectral.DirectCauchy
