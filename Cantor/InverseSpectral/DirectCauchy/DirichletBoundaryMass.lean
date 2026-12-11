module

public import Cantor.InverseSpectral.DirectCauchy.DominatedBoundaryIntegral
public import Cantor.InverseSpectral.DirectCauchy.OriginalPositiveDirichlet

/-! # Actual Dirichlet families are locally bounded by their boundary mass

The bound uses the literal point harmonic measures and their proved
compact-uniform domination by the infinity measure. A nonnegative
continuous datum of bounded infinity mass therefore has a Dirichlet
extension bounded uniformly on each compact interior set, independently
of its supremum on the carrier. The original-set theorem constructs the
extensions and discharges the measure-comparison hypotheses.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem dirichlet_family_locally_bounded_of_boundary_mass {K : Set ℝ}
    {mu : ℂ→Measure K} {nu : Measure K}
    (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    (hdom : ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu)
    (f : ℕ→C(K,ℝ)) (hf0 : ∀n x,0≤f n x) (hfi : ∀n,Integrable (f n) nu)
    {M : ℝ} (hM : 0≤M) (hmass : ∀n,(∫x,f n x∂nu)≤M)
    (W : ∀n,BoundedDirichletInfinityWitness K (f n)) :
    ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀n p,p∈S → |(W n).extension p|≤C := by
  intro S hS hSK
  obtain ⟨C,hC,hbound⟩ := hdom S hS hSK
  refine ⟨C*M,mul_nonneg hC hM,?_⟩
  intro n p hp
  have hi := integral_error_le_of_measure_le_smul hC (hbound p hp) (hfi n)
    (integrable_zero K ℝ nu)
  have hnorm : (fun x : K => ‖f n x-(0:K→ℝ) x‖)=(f n:K→ℝ) := by
    funext x
    simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs,abs_of_nonneg (hf0 n x)]
  rw [hnorm] at hi
  simp only [Pi.zero_apply,integral_zero,sub_zero] at hi
  rw [(hmu p).2.2 (f n) (W n)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (hmass n) hC)

theorem exists_actual_original_dirichlet_family_of_boundary_mass {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {mu : ℂ→Measure (compactSpectrum E)} {nu : Measure (compactSpectrum E)}
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (f : ℕ→C(compactSpectrum E,ℝ)) (hf0 : ∀n x,0≤f n x)
    {M : ℝ} (hM : 0≤M) (hmass : ∀n,(∫x,f n x∂nu)≤M) :
    ∃W : ∀n,BoundedDirichletInfinityWitness (compactSpectrum E) (f n),
      (∀n z,0≤(W n).extension z) ∧
      ∀S : Set ℂ,IsCompact S → S⊆(realCarrier (compactSpectrum E))ᶜ →
        ∃C : ℝ,0≤C ∧ ∀n p,p∈S → |(W n).extension p|≤C := by
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  letI : IsProbabilityMeasure nu := hnu.1
  have hpositive (g : C(compactSpectrum E,ℝ)) (hg : 0≤g) :
      ∃W : BoundedDirichletInfinityWitness (compactSpectrum E) g,∀z,0≤W.extension z :=
    actual_original_positive_dirichlet_solutions hE hmin hU hk hden g (fun x => hg x)
  choose W hW0 using (fun n =>
    actual_original_positive_dirichlet_solutions hE hmin hU hk hden (f n) (hf0 n))
  have hdom (S : Set ℂ) (hS : IsCompact S) (hSK : S⊆(realCarrier (compactSpectrum E))ᶜ) :
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu := by
    obtain ⟨C,hC,hbound⟩ := harmonic_measures_compact_infinity_comparable
      (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
      hpositive hS hSK hmu hnu
    exact ⟨C,zero_le_one.trans hC,fun p hp => (hbound p hp).1⟩
  have hfi (n : ℕ) : Integrable (f n) nu := by
    simpa only [integrableOn_univ] using
      (f n).continuous.continuousOn.integrableOn_compact isCompact_univ
  exact ⟨W,hW0,dirichlet_family_locally_bounded_of_boundary_mass hmu hdom f hf0 hfi hM hmass W⟩

#print axioms dirichlet_family_locally_bounded_of_boundary_mass
#print axioms exists_actual_original_dirichlet_family_of_boundary_mass

end Cantor.InverseSpectral.DirectCauchy
