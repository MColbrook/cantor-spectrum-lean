module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.UniformInverse
public import Cantor.InverseSpectral.InfiniteAbel.AbelSurjectivity

/-! # Inverses for the actual corrected Abel maps

Forward convergence and surjectivity use only the genuinely constructed
original data. This file keeps injectivity of the literal infinite Abel
map explicit: it is the separate DCT obligation, rather than a conclusion
of finite compactness. Given that injectivity, the actual inverse maps
converge uniformly on the complete character torus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Filter Set
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def correctedAbelHomeomorph (n : ℕ) : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ)) :=
  finiteProductAbelHomeomorph (d.corrected (d.corrected_subsequence (n+1)))
    (d.labels (d.corrected_subsequence (n+1)))

theorem tendstoUniformly_correctedAbelHomeomorph
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) :
    TendstoUniformly (fun n theta => d.correctedAbelHomeomorph n theta)
      (d.originalAbelMap hE hmin hU) atTop := by
  have hshift : StrictMono (fun n : ℕ => n+1) := fun i j hij => Nat.add_lt_add_right hij 1
  apply tendstoUniformly_finiteProductAbelHomeomorph
    (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (fun n => d.labels (d.corrected_subsequence (n+1)))
    (d.corrected_subsequence_strictMono.tendsto_atTop.comp hshift.tendsto_atTop)
  exact d.tendstoUniformly_correctedAbelMap_coordinate hE hmin hU

def originalAbelHomeomorph (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) :
    Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ)) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (d.originalAbelMap hE hmin hU) ⟨hinj,
      surjective_actualInfiniteAbelMap hE hmin hU d.enumeration d.original d.labels
        d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one
        d.density d.original_budget⟩)
    (continuous_actualInfiniteAbelMap hE hmin hU d.enumeration d.original d.labels
      d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density)

theorem originalAbelHomeomorph_apply (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) (theta : Divisors ℕ) :
    d.originalAbelHomeomorph hE hmin hU hinj theta = d.originalAbelMap hE hmin hU theta := rfl

theorem tendstoUniformly_correctedAbelHomeomorph_inverse
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (hinj : Function.Injective (d.originalAbelMap hE hmin hU)) :
    TendstoUniformly (fun n t => (d.correctedAbelHomeomorph n).symm t)
      (d.originalAbelHomeomorph hE hmin hU hinj).symm atTop :=
  tendstoUniformly_homeomorph_inverse d.correctedAbelHomeomorph
    (d.originalAbelHomeomorph hE hmin hU hinj)
    (d.tendstoUniformly_correctedAbelHomeomorph hE hmin hU)

#print axioms tendstoUniformly_correctedAbelHomeomorph
#print axioms originalAbelHomeomorph
#print axioms originalAbelHomeomorph_apply
#print axioms tendstoUniformly_correctedAbelHomeomorph_inverse

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
