module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.InverseBoundary

/-! # The genuine ordinary real-axis inverse of a finite comb map

A positive real boundary value away from all slit bases has a unique
real preimage. Two preimages would force a real-coordinate plateau;
its interior cannot have zero imaginary value, by genuine Schwarz
reflection and the strong harmonic minimum principle. Properness then
gives the actual inverse limit from inside the comb.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem ordinary_real_fiber_subsingleton {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hmono : Monotone (fun x : ℝ => (F (x:ℂ)).re))
    {u : ℝ} (hu : 0 < u) (hnot : ∀ j, u ≠ D.position j) :
    {x : ℝ | F (x:ℂ) = (u:ℂ)}.Subsingleton := by
  have hbad (x y : ℝ) (hx : F (x:ℂ) = (u:ℂ)) (hy : F (y:ℂ) = (u:ℂ)) (hxy : x < y) : False := by
    have hline : ∀ t ∈ Ioo x y, (F (t:ℂ)).re = u := by
      intro t ht
      have hl := hmono ht.1.le
      have hh := hmono ht.2.le
      change (F (x:ℂ)).re ≤ (F (t:ℂ)).re at hl
      change (F (t:ℂ)).re ≤ (F (y:ℂ)).re at hh
      rw [hx,Complex.ofReal_re] at hl
      rw [hy,Complex.ofReal_re] at hh
      exact le_antisymm hh hl
    let c : ℝ := (x+y)/2
    have hc : c ∈ Ioo x y := ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
    have hcre := hline c hc
    have hzero : (F (c:ℂ)).im = 0 := by
      have hB := D.real_boundary_mem_frontier hFc hFd hFU c
      rcases hB with (h | h) | h
      · exact h.2
      · exact False.elim (hu.ne' (hcre.symm.trans h.1))
      · obtain ⟨_,j,hj,_⟩ := h
        exact False.elim (hnot j (hcre.symm.trans hj))
    exact boundary_plateau_excludes_imaginary_zero hFc hFd
      (fun z hz => (hFU.mapsTo hz).2.1) hline hc hzero
  intro x hx y hy
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hbad x y hx hy h
  · exact hbad y x hy hx h

theorem exists_ordinary_inverse_boundary {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    (hmono : Monotone (fun x : ℝ => (F (x:ℂ)).re))
    {u : ℝ} (hu : 0 < u) (hnot : ∀ j, u ≠ D.position j) :
    ∃ q : ℝ, 0 < q ∧ F (q:ℂ) = (u:ℂ) ∧
      Tendsto (invFunOn F upperHalfPlaneSet) (𝓝[D.domain] (u:ℂ)) (𝓝 (q:ℂ)) := by
  obtain ⟨q,hq⟩ := D.exists_real_boundary_preimage hFc hFU hFinf
    (w := (u:ℂ)) (Or.inl (Or.inl ⟨hu.le,rfl⟩))
  have hqp : 0 < q := by
    by_contra hn
    have h := hmono (le_of_not_gt hn)
    change (F (q:ℂ)).re ≤ (F (0:ℂ)).re at h
    rw [hq,hF0,Complex.ofReal_re,Complex.zero_re] at h
    exact hu.not_ge h
  refine ⟨q,hqp,hq,D.tendsto_inverse_of_unique_closed_fiber hFc hFU hFinf ?_⟩
  intro z hz hzu
  have hzi : z.im = 0 := by
    by_contra hn
    have hpos : 0 < z.im := lt_of_le_of_ne hz (Ne.symm hn)
    have h := (hFU.mapsTo hpos).2.1
    rw [hzu,Complex.ofReal_im] at h
    exact lt_irrefl _ h
  have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hzi])
  rw [heq] at hzu ⊢
  congr 1
  exact D.ordinary_real_fiber_subsingleton hFc hFd hFU hmono hu hnot hzu hq

#print axioms ordinary_real_fiber_subsingleton
#print axioms exists_ordinary_inverse_boundary

end Cantor.InverseSpectral.Comb.Data
