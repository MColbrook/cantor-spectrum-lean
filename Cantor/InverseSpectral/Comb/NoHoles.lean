module

public import Cantor.InverseSpectral.Comb.Domain
public import TauCeti.Topology.FilledHull
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Upward plane domains have no bounded complementary components

Every point outside such a set lies on an entire downward ray outside it.
That connected ray is unbounded, so its complementary connected component
is unbounded. The actual comb consequently contains its filled hull.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Complex Set Bornology TauCeti

theorem filledHull_subset_of_upward {U : Set ℂ}
    (hup : ∀ {z w : ℂ}, z∈U → w.re=z.re → z.im≤w.im → w∈U) :
    filledHull U⊆U := by
  intro z hz
  by_contra hzU
  let R : Set ℂ := (fun t : ℝ => z-(t:ℂ)*I) '' Ici 0
  have hcont : Continuous (fun t : ℝ => z-(t:ℂ)*I) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hRconn : IsPreconnected R := isPreconnected_Ici.image _ hcont.continuousOn
  have hzR : z∈R := ⟨0,le_rfl,by simp⟩
  have hRsub : R⊆Uᶜ := by
    rintro w ⟨t,ht,rfl⟩ hw
    apply hzU
    apply hup hw
    · simp
    · simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      have ht0 : 0≤t := ht
      linarith
  have hcomponent := hRconn.subset_connectedComponentIn hzR hRsub
  have hbounded : IsBounded R := (mem_filledHull_iff.mp hz).subset hcomponent
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hbounded
  have hB0 : 0≤B := (norm_nonneg z).trans (hB z hzR)
  let t := B+|z.im|+1
  have ht : 0≤t := by dsimp [t]; positivity
  have hnorm := hB (z-(t:ℂ)*I) ⟨t,ht,rfl⟩
  have him := (abs_im_le_norm (z-(t:ℂ)*I)).trans hnorm
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero] at him
  have hneg := neg_abs_le (z.im-t)
  have habs := le_abs_self z.im
  dsimp [t] at him hneg
  linarith

namespace Data

variable {J : Type*} (D : Data J)

theorem filledHull_domain_subset : filledHull D.domain⊆D.domain :=
  filledHull_subset_of_upward (fun hz hre him => D.mem_of_re_eq_of_im_ge hz hre him)

#print axioms filledHull_domain_subset

end Data

#print axioms filledHull_subset_of_upward

end Cantor.InverseSpectral.Comb
