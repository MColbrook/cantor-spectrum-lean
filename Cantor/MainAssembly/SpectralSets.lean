module

public import Cantor.CoverAsymptotics.FiniteSumCovers
public import Cantor.Geometry

/-! # Exact nonnegative spectral sum algebra for the main theorem

Clipping a finite sum to [0,1] permits clipping each nonnegative summand.
Combining this with the proved half-line identity connects the geometric
construction's compact k-fold slice to the full unbounded spectral sum.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set
open scoped BigOperators Pointwise

theorem minkowskiCopies_clip {A : Set ℝ} (hA : A⊆Ici 0) (k : ℕ) :
    Cantor.minkowskiCopies k A ∩ Icc 0 1 =
      Cantor.minkowskiCopies k (A ∩ Icc 0 1) ∩ Icc 0 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,hsum⟩ := (Cantor.mem_minkowskiCopies_iff k).mp hx.1
    refine ⟨(Cantor.mem_minkowskiCopies_iff k).mpr ⟨v,?_,hsum⟩,hx.2⟩
    intro i
    refine ⟨hv i,hA (hv i),?_⟩
    have hi : v i ≤ ∑ j : Fin k, v j :=
      Finset.single_le_sum (fun j _ => hA (hv j)) (Finset.mem_univ i)
    rw [hsum] at hi
    exact hi.trans hx.2.2
  · intro hx
    obtain ⟨v,hv,hsum⟩ := (Cantor.mem_minkowskiCopies_iff k).mp hx.1
    exact ⟨(Cantor.mem_minkowskiCopies_iff k).mpr
      ⟨v,fun i => (hv i).1,hsum⟩,hx.2⟩

theorem clipped_add_eq_of_clipped_eq {A D B : Set ℝ}
    (hA : A⊆Ici 0) (hD : D⊆Ici 0) (hB : B⊆Icc 0 1)
    (hclip : A∩Icc 0 1=D∩Icc 0 1) :
    ((A∩Icc 0 1)+B)∩Icc 0 1 = (D+B)∩Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨a,ha,b,hb,hab⟩,hx⟩
    have haD : a∈D := (hclip ▸ ha).1
    exact ⟨⟨a,haD,b,hb,hab⟩,hx⟩
  · rintro ⟨⟨a,ha,b,hb,hab⟩,hx⟩
    have haI : a∈Icc 0 1 := ⟨hD ha,by linarith [(hB hb).1,hx.2]⟩
    have haA : a∈A∩Icc 0 1 := hclip.symm ▸ (show a∈D∩Icc 0 1 from ⟨ha,haI⟩)
    exact ⟨⟨a,haA,b,hb,hab⟩,hx⟩

theorem repeated_spectrum_halfLine_identity {A B : Set ℝ}
    (hA : A⊆Ici 0) (h0 : (0:ℝ)∈A) (hB : B⊆Icc 0 1) (k : ℕ) :
    Cantor.minkowskiCopies k A+(B∪Ici 1) =
      ((Cantor.minkowskiCopies k (A∩Icc 0 1)+B)∩Icc 0 1)∪Ici 1 := by
  rw [Cantor.halfLine_sum_identity (Cantor.nonnegative_minkowskiCopies hA k)
    (Cantor.zero_mem_minkowskiCopies h0 k) hB]
  have hD : Cantor.minkowskiCopies k (A∩Icc 0 1)⊆Ici 0 :=
    Cantor.nonnegative_minkowskiCopies
      (fun x (hx : x∈A∩Icc 0 1) => hA hx.1) k
  rw [clipped_add_eq_of_clipped_eq (Cantor.nonnegative_minkowskiCopies hA k) hD hB
    (minkowskiCopies_clip hA k)]

#print axioms minkowskiCopies_clip
#print axioms clipped_add_eq_of_clipped_eq
#print axioms repeated_spectrum_halfLine_identity

end Cantor.MainAssembly
