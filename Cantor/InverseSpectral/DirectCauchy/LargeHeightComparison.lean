module

public import Cantor.InverseSpectral.DirectCauchy.AllExteriorInfinityHarnack
public import Cantor.InverseSpectral.DirectCauchy.CompactHarmonicMeasureComparison
public import Cantor.InverseSpectral.DirectCauchy.OriginalPositiveDirichlet

/-! # Actual point/infinity comparison at every sufficiently large height

The compact upper cap controls every remaining point after the uniform
exterior comparison. Actual positive Dirichlet solutions turn this into
measure domination and literal continuous-data integral bounds, with
only the original set assumptions in the final wrappers.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem exists_upper_strip_infinity_harnack {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc (0:ℝ) 1) :
    ∃C : ℝ,1≤C ∧ ∀H : ℂ→ℝ,∀L : ℝ,HarmonicOnNhd H (realCarrier K)ᶜ →
      (∀z,0≤H z) → Tendsto H (cobounded ℂ) (𝓝 L) →
      ∀p : ℂ,(1/128:ℝ)≤p.im → H p≤C*L := by
  let S : Set ℂ := closedBall 0 2∩{p : ℂ|(1/128:ℝ)≤p.im}
  have hS : IsCompact S := (isCompact_closedBall (0:ℂ) 2).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hSK : S⊆(realCarrier K)ᶜ := by
    intro p hp hcarrier
    have h := hp.2
    change (1/128:ℝ)≤p.im at h
    rw [hcarrier.1] at h
    norm_num at h
  obtain ⟨Cc,hCc,hcompact⟩ := exists_compact_infinity_harnack_on_unit_carrier hK hK01 hS hSK
  obtain ⟨Ce,hCe,hexterior⟩ := exists_uniform_all_exterior_infinity_harnack
  have hout : (closedBall (0:ℂ) 1)ᶜ⊆(realCarrier K)ᶜ := by
    intro z hz hcarrier
    apply hz
    have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hcarrier.1])
    rw [mem_closedBall_zero_iff,hzr,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hK01 hcarrier.2).1]
    exact (hK01 hcarrier.2).2
  refine ⟨max Cc Ce,hCc.trans (le_max_left _ _),?_⟩
  intro H L hH hH0 hHL p hp
  have hL0 : 0≤L := ge_of_tendsto hHL (Eventually.of_forall hH0)
  by_cases hlarge : 2≤‖p‖
  · exact (hexterior H L (hH.mono hout) hH0 hHL p hlarge).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0)
  · have hpS : p∈S := ⟨by simpa only [mem_closedBall_zero_iff] using le_of_not_ge hlarge,hp⟩
    exact (hcompact H L hH hH0 hHL p hpS).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)

theorem actual_original_large_height_measure_domination {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃C : ℝ,1≤C ∧ ∀p : ℂ,(1/128:ℝ)≤p.im → mu p≤ENNReal.ofReal C•nu := by
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  letI : nu.Regular := hnu.2.1
  obtain ⟨C,hC,hbound⟩ := exists_upper_strip_infinity_harnack
    (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
  refine ⟨C,hC,?_⟩
  intro p hp
  letI : (mu p).Regular := (hmu p).2.1
  apply compact_measure_le_smul_of_continuous_integral_le (zero_le_one.trans hC)
  intro f hf
  obtain ⟨W,hW⟩ := actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf
  rw [(hmu p).2.2 f W,hnu.2.2 f W]
  exact hbound W.extension W.value W.harmonic hW W.limit p hp

theorem actual_original_large_height_test_integral_bound {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃C : ℝ,1≤C ∧ ∀c∈compactSpectrum E,∀y : ℝ,(1/128:ℝ)≤y →
      ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤C*(∫x,f x∂nu) := by
  obtain ⟨C,hC,hbound⟩ := exists_upper_strip_infinity_harnack
    (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
  refine ⟨C,hC,?_⟩
  intro c hc y hy f hf
  obtain ⟨W,hW⟩ := actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf
  rw [(hmu _).2.2 f W,hnu.2.2 f W]
  exact hbound W.extension W.value W.harmonic hW W.limit _ (by simpa using hy)

#print axioms exists_upper_strip_infinity_harnack
#print axioms actual_original_large_height_measure_domination
#print axioms actual_original_large_height_test_integral_bound

end Cantor.InverseSpectral.DirectCauchy
