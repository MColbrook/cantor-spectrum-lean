module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.PhysicalIdentity
public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.VariableTraceMass

/-! # The actual corrected physical potentials converge uniformly

All stages use the same full character frequencies -u_j/pi. The genuine
corrected total gap budget and fixed physical endpoint limits control the
trace tails. The only remaining hypothesis in this assembly is injectivity
of the literal infinite Abel map, separately required from DCT.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Filter Set
open Cantor.MainAssembly Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.FiniteGapData
open scoped Topology BigOperators BoundedContinuousFunction

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def physicalFrequencies (j : ℕ) : ℝ := -d.comb.position j/Real.pi

def correctedPhysicalWidth (n j : ℕ) : ℝ :=
  extendedFiniteRight (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (fun n => d.labels (d.corrected_subsequence (n+1))) n j -
  extendedFiniteLeft (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (fun n => d.labels (d.corrected_subsequence (n+1))) n j

def correctedPhysicalTerm (n j : ℕ) : ℝ →ᵇ ℝ :=
  inverseTraceTerm (d.correctedAbelHomeomorph n) d.physicalFrequencies
    (d.correctedPhysicalWidth n j) j

def originalPhysicalTerm (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) (j : ℕ) : ℝ →ᵇ ℝ :=
  inverseTraceTerm (d.originalAbelHomeomorph hE hmin hU hinj) d.physicalFrequencies
    (d.enumeration j).width j

def correctedPhysicalPotential (n : ℕ) : ℝ →ᵇ ℝ :=
  (d.corrected (d.corrected_subsequence (n+1))).finiteTracePotential
    (physicalDirection (d.corrected_subsequence (n+1)))

def originalPhysicalPotential (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) : ℝ →ᵇ ℝ :=
  ∑' j, d.originalPhysicalTerm hE hmin hU hinj j

theorem sum_correctedPhysicalTerm (n : ℕ) :
    (∑ j ∈ Finset.range (d.corrected_subsequence (n+1)), d.correctedPhysicalTerm n j) =
      d.correctedPhysicalPotential n := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hterms : (fun j : Fin (d.corrected_subsequence (n+1)) =>
      d.correctedPhysicalTerm n j.val) = fun j =>
      inverseTraceTerm (d.correctedAbelHomeomorph n) d.physicalFrequencies
        ((d.corrected (d.corrected_subsequence (n+1))).right
            (d.labels (d.corrected_subsequence (n+1)) j)-
          (d.corrected (d.corrected_subsequence (n+1))).left
            (d.labels (d.corrected_subsequence (n+1)) j)) j.val := by
    funext j
    simp only [correctedPhysicalTerm, correctedPhysicalWidth,
      extendedFiniteRight, extendedFiniteLeft, dif_pos j.isLt]
  rw [hterms]
  apply finiteProduct_physical_trace_terms
  intro i
  rw [d.corrected_position]
  rfl

theorem tendsto_correctedPhysicalTerm (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) (j : ℕ) :
    Tendsto (fun n => d.correctedPhysicalTerm n j) atTop
      (𝓝 (d.originalPhysicalTerm hE hmin hU hinj j)) := by
  have hends := d.tendsto_shifted_extended_finite_endpoints hE hmin hU j
  exact tendsto_inverseTraceTerm
    (d.tendstoUniformly_correctedAbelHomeomorph_inverse hE hmin hU hinj)
    d.physicalFrequencies (hends.2.sub hends.1) j

theorem tendsto_correctedPhysicalPotential (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    Tendsto d.correctedPhysicalPotential atTop
      (𝓝 (d.originalPhysicalPotential hE hmin hU hinj)) := by
  have hM : Tendsto (fun n => d.corrected_subsequence (n+1)) atTop atTop :=
    d.corrected_subsequence_strictMono.tendsto_atTop.comp
      (show StrictMono (fun n : ℕ => n+1) from fun i j hij => Nat.add_lt_add_right hij 1).tendsto_atTop
  have hsum : Summable (fun j : ℕ => (d.enumeration j).width) :=
    hgap.comp_injective d.enumeration.injective
  have hlim := tendsto_variableBandTrace_of_width_limits
    (fun n => d.corrected_subsequence (n+1)) hM d.correctedPhysicalTerm
    (d.originalPhysicalTerm hE hmin hU hinj) (fun j => (d.enumeration j).width)
    d.correctedPhysicalWidth hsum
    (fun j => norm_inverseTraceTerm_le _ _ (d.enumeration j).width_pos.le j)
    (d.tendsto_correctedPhysicalTerm hE hmin hU hinj) ?_ ?_ ?_
  · simpa only [d.sum_correctedPhysicalTerm, originalPhysicalPotential] using hlim
  · intro n j _
    exact norm_inverseTraceTerm_le _ _
      (sub_nonneg.mpr (extendedFiniteLeft_le_right _ _ n j)) j
  · intro j
    have hends := d.tendsto_shifted_extended_finite_endpoints hE hmin hU j
    exact hends.2.sub hends.1
  · intro n
    rw [d.enumeration.tsum_eq (fun g => g.width), ← Fin.sum_univ_eq_sum_range]
    have heq : (∑ j : Fin (d.corrected_subsequence (n+1)), d.correctedPhysicalWidth n j.val) =
        ∑ i : Fin (d.corrected_subsequence (n+1)),
          ((d.corrected (d.corrected_subsequence (n+1))).right i-
            (d.corrected (d.corrected_subsequence (n+1))).left i) := by
      calc
        _ = ∑ j : Fin (d.corrected_subsequence (n+1)),
            ((d.corrected (d.corrected_subsequence (n+1))).right
                (d.labels (d.corrected_subsequence (n+1)) j)-
              (d.corrected (d.corrected_subsequence (n+1))).left
                (d.labels (d.corrected_subsequence (n+1)) j)) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [correctedPhysicalWidth, extendedFiniteRight, extendedFiniteLeft, dif_pos j.isLt]
        _ = _ := (d.labels (d.corrected_subsequence (n+1))).sum_comp
          (fun i => (d.corrected (d.corrected_subsequence (n+1))).right i-
            (d.corrected (d.corrected_subsequence (n+1))).left i)
    rw [heq]
    exact d.corrected_budget _

theorem bohrAlmostPeriodic_originalPhysicalPotential
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    Cantor.BohrAlmostPeriodic (d.originalPhysicalPotential hE hmin hU hinj) :=
  Cantor.bohrAlmostPeriodic_of_tendsto
    (fun n => (d.corrected (d.corrected_subsequence (n+1))).bohrAlmostPeriodic_finiteTracePotential _)
    (d.tendsto_correctedPhysicalPotential hE hmin hU hinj hgap)

theorem norm_originalPhysicalPotential_le
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ‖d.originalPhysicalPotential hE hmin hU hinj‖ ≤ ∑' g : ComplementaryGap E, g.width := by
  rw [← d.enumeration.tsum_eq (fun g => g.width)]
  exact tsum_of_norm_bounded (hgap.comp_injective d.enumeration.injective).hasSum
    (fun j => norm_inverseTraceTerm_le _ _ (d.enumeration j).width_pos.le j)

#print axioms sum_correctedPhysicalTerm
#print axioms tendsto_correctedPhysicalTerm
#print axioms tendsto_correctedPhysicalPotential
#print axioms bohrAlmostPeriodic_originalPhysicalPotential
#print axioms norm_originalPhysicalPotential_le

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
