module

public import Cantor.InverseSpectral.InfiniteAbel.CompactLogPotential
public import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm

/-! # Genuine harmonicity and reflection of a compact logarithmic potential

The actual finite measure is mapped to its compact planar carrier. The
canonical harmonic-integral theorem applies off that carrier, with its
literal log kernel. Reflection is checked directly in the integral.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem compactLogPotential_harmonic {K : Set ℝ} (hK : IsCompact K) (mu : Measure K)
    [IsFiniteMeasure mu] : HarmonicOnNhd (compactLogPotential K mu) (realCarrier K)ᶜ := by
  let embed : K → ℂ := fun t=>(t.val : ℂ)
  have hembed : Continuous embed := Complex.continuous_ofReal.comp continuous_subtype_val
  let sigma : Measure ℂ := Measure.map embed mu
  haveI : IsFiniteMeasure sigma := inferInstance
  let L : Set ℂ := Complex.ofReal '' K
  have hL : IsCompact L := hK.image Complex.continuous_ofReal
  have hsigma : sigma Lᶜ=0 := by
    rw [Measure.map_apply hembed.measurable hL.measurableSet.compl]
    have hpre : embed ⁻¹' Lᶜ=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ht ⟨t.val,t.property,rfl⟩
    rw [hpre,measure_empty]
  have hlog : ∀z : ℂ,z≠0 → HarmonicAt (fun w : ℂ=>Real.log ‖w‖) z := by
    intro z hz
    simpa only [sub_zero] using harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex (a:=0) hz
  have hraw := harmonicOnNhd_integral_comp_sub_mul (σ:=sigma) (g:=fun _=>(1 : ℝ)) hlog hL hsigma (integrable_const 1)
  have heq : (fun z : ℂ=>∫w : ℂ,Real.log ‖z-w‖*(1 : ℝ)∂sigma)=compactLogPotential K mu := by
    funext z
    simp only [mul_one]
    exact integral_map_of_stronglyMeasurable hembed.measurable
      ((Real.measurable_log.comp (by fun_prop : Measurable (fun w : ℂ=>‖z-w‖))).stronglyMeasurable)
  rw [heq] at hraw
  apply hraw.mono
  intro z hz hzL
  apply hz
  obtain ⟨t,ht,rfl⟩ := hzL
  exact ⟨by simp,by simpa only [ofReal_re] using ht⟩

theorem compactLogPotential_conj (K : Set ℝ) (mu : Measure K) (z : ℂ) :
    compactLogPotential K mu (conj z)=compactLogPotential K mu z := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    change Real.log ‖conj z-(t.val : ℂ)‖=Real.log ‖z-(t.val : ℂ)‖
    have heq : conj z-(t.val : ℂ)=conj (z-(t.val : ℂ)) := by simp
    rw [heq,Complex.norm_conj])

#print axioms compactLogPotential_harmonic
#print axioms compactLogPotential_conj

end Cantor.InverseSpectral.InfiniteAbel
