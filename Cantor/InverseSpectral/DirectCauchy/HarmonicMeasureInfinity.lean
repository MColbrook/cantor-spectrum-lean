module

public import Cantor.InverseSpectral.DirectCauchy.DirichletInfinityFunctional
public import Cantor.InverseSpectral.Realization.GapExhaustion

/-! # Constructed actual harmonic probability measure at infinity

Only the original homogeneous half-line set assumptions occur in the
existence theorem. The actual Dirichlet exhaustion, continuous range-
preserving extensions, bounded uniqueness, actual planar infinity limits
and canonical compact Riesz--Markov theorem construct the measure.
It integrates every continuous carrier datum to the actual limit of
EVERY bounded harmonic extension of that datum. No measure density or
A1/Hardy/DCT conclusion is assumed or asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

def IsHarmonicMeasureAtInfinity (K : Set ℝ) (mu : Measure K) : Prop :=
  IsProbabilityMeasure mu ∧ mu.Regular ∧
    ∀f : C(K,ℝ),∀W : BoundedDirichletInfinityWitness K f,∫x,f x∂mu=W.value

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem exists_actual_original_compact_harmonic_measure :
    ∃mu : Measure (compactSpectrum E),IsHarmonicMeasureAtInfinity (compactSpectrum E) mu := by
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  have hK := isClosed_compactSpectrum hE hmin
  have hbK := (isCompact_compactSpectrum hE hmin).isBounded
  have hmK : 0<volume.real (compactSpectrum E) :=
    ENNReal.toReal_pos (compactSpectrum_measure_pos hE hmin hk hk1 hden).ne' hbK.measure_lt_top.ne
  have hsolve (f : C(compactSpectrum E,ℝ)) :
      Nonempty (BoundedDirichletInfinityWitness (compactSpectrum E) f) := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_norm_bounded_compact_dirichlet enum D labels ha hb hE hmin hU hk hk1 hden f
    exact ⟨⟨H,hHc,⟨‖f‖,hHb⟩,hHh,htrace,L,hL⟩⟩
  have hpositive (f : C(compactSpectrum E,ℝ)) (hf : 0≤f) :
      ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) f,∀z,0≤W.extension z := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_nonnegative_compact_dirichlet enum D labels ha hb hE hmin hU hk hk1 hden f hf
    have hbound (z : ℂ) : |H z|≤‖f‖ := by rw [abs_of_nonneg (hHb z).1];exact (hHb z).2
    exact ⟨⟨H,hHc,⟨‖f‖,hbound⟩,hHh,htrace,L,hL⟩,fun z => (hHb z).1⟩
  obtain ⟨mu,hmu,hreg,heval⟩ :=
    exists_harmonic_probability_measure_of_actual_dirichlet_solutions hK hbK hmK hsolve hpositive
  refine ⟨mu,hmu,hreg,?_⟩
  intro f W
  obtain ⟨V,hV⟩ := heval f
  exact hV.trans (BoundedDirichletInfinityWitness.value_unique hK hbK hmK V W)

omit enum D labels ha hb hk1 in
theorem exists_actual_homogeneous_harmonic_measure [Infinite (ComplementaryGap E)] :
    ∃mu : Measure (compactSpectrum E),IsHarmonicMeasureAtInfinity (compactSpectrum E) mu := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk (by norm_num)
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  exact exists_actual_original_compact_harmonic_measure enum D labels ha hb hE hmin hU hkap hkap1 hd

#print axioms exists_actual_original_compact_harmonic_measure
#print axioms exists_actual_homogeneous_harmonic_measure

end Cantor.InverseSpectral.DirectCauchy
