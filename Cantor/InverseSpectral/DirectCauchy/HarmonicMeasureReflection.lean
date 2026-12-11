module

public import Cantor.InverseSpectral.DirectCauchy.OriginalPositiveDirichlet
public import Cantor.InverseSpectral.DirectCauchy.DirichletWitnessBcf
public import Cantor.InverseSpectral.DirectCauchy.MeasurableHarmonicExtension

/-! # Actual reflection symmetry of point harmonic measures

Bounded Dirichlet uniqueness has already proved reflection symmetry of
each actual continuous-data solution. The canonical continuous-test
measure comparison therefore identifies the actual point measures at
conjugate points. Their literal integrals agree for every real datum;
no kernel symmetry, boundary-limit or measurability premise is added.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ComplexConjugate

theorem actual_point_harmonic_measure_reflection {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (hb : IsBounded K) (hm : 0<volume.real K)
    (hpositive : ∀f : C(K,ℝ),0≤f →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    (mu : ℂ→Measure K) (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p)) (p : ℂ) :
    mu (conj p)=mu p := by
  have hle (q : ℂ) : mu (conj q)≤mu q := by
    letI : (mu q).Regular := (hmu q).2.1
    letI : (mu (conj q)).Regular := (hmu (conj q)).2.1
    apply compact_measure_le_of_continuous_integral_le
    intro f hf
    obtain ⟨W,hW⟩ := hpositive f hf
    rw [(hmu _).2.2 f W,(hmu _).2.2 f W,W.reflection_symmetric hK hb hm q]
  exact le_antisymm (hle p) (by simpa only [conj_conj] using! hle (conj p))

theorem actual_original_point_harmonic_measure_reflection {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) (p : ℂ) :
    mu (conj p)=mu p := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  have hK := isCompact_compactSpectrum hE hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  have hm : 0<volume.real (compactSpectrum E) := ENNReal.toReal_pos
    (compactSpectrum_measure_pos hE hmin hkap hkap1 hd).ne' hK.measure_lt_top.ne
  exact actual_point_harmonic_measure_reflection hK.isClosed hK.isBounded hm
    (fun f hf => actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf) mu hmu p

theorem actual_original_boundary_harmonic_integral_reflection {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (g : compactSpectrum E→ℝ) (p : ℂ) :
    boundaryHarmonicIntegral mu g (conj p)=boundaryHarmonicIntegral mu g p := by
  unfold boundaryHarmonicIntegral
  rw [actual_original_point_harmonic_measure_reflection hE hmin hU hk hden mu hmu p]

#print axioms actual_point_harmonic_measure_reflection
#print axioms actual_original_point_harmonic_measure_reflection
#print axioms actual_original_boundary_harmonic_integral_reflection

end Cantor.InverseSpectral.DirectCauchy
