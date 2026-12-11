module

public import Cantor.InverseSpectral.Realization.Boundary.LimitOrigin
public import Cantor.InverseSpectral.Realization.OriginalSpectralMap

/-! # Constructed original-set spectral map with proved boundary decay

The actual finite spectra contain the original set, by the original gap
definitions. The physical budget and original homogeneity therefore
discharge every premise of the common boundary modulus. The constructed
infinite map has vanishing imaginary boundary values on E and a proved
zero origin approach on the negative spectral ray.

Full boundary continuity of the complex map and the complete infinite
comb image are not asserted by this module.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped BigOperators Topology

theorem labeled_prefix_bands_contains_original {E : Set ℝ} (hmin : IsLeast E 0)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right) (n : ℕ) :
    E⊆(D n).finiteBands := by
  intro x hx
  refine ⟨hmin.2 hx,?_⟩
  intro hgap
  obtain ⟨i,hi⟩ := mem_iUnion.mp hgap
  let j : Fin n := (labels n).symm i
  have hl : (D n).left i=(enum j.val).left := by simpa only [j,Equiv.apply_symm_apply] using ha n j
  have hr : (D n).right i=(enum j.val).right := by simpa only [j,Equiv.apply_symm_apply] using hb n j
  exact (enum j.val).not_mem (by simpa only [hl,hr] using hi) hx

theorem exists_actual_spectral_map_with_boundary_decay {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ∃c : ComplementaryGap E→ℝ, ∃F : ℂ→ℂ,
      (∀g, c g∈Icc g.left g.right) ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, HasDerivAt (F ∘ spectralPrincipalRoot)
        (spectralCriticalDifferential c z) z) ∧
      InjOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, 0<(F (spectralPrincipalRoot z)).re ∧ 0<(F (spectralPrincipalRoot z)).im) ∧
      (∀w∈upperHalfPlaneSet, ‖F w-w‖≤(∑'g : ComplementaryGap E, g.width)/(2*w.im)) ∧
      (∀x∈E, Tendsto (fun z => (F (spectralPrincipalRoot z)).im)
        (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 0)) ∧
      Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => (F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)/((y:ℂ)*I))
        atTop (𝓝 1) := by
  let kap : ℝ := min kappa 1
  have hk : 0<kap := lt_min hkappa (by norm_num)
  have hk1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hlim⟩ :=
    exists_actual_gap_critical_subsequence hmin hk hd
  have hsum : Summable (fun j => (enum j).right-(enum j).left) :=
    hgap.comp_injective enum.injective
  have hbudget n := finite_gap_prefix_budget D labels (fun j => (enum j).left)
    (fun j => (enum j).right) ha hb (fun j => (enum j).left_lt_right.le) hsum n
  have hsubset n := labeled_prefix_bands_contains_original hmin enum D labels ha hb n
  obtain ⟨t,F,ht,hF,hconv,hθconv,hder,hinj,hquad,hbound,haxis,hnorm⟩ :=
    exists_actual_infiniteSpectralMap_limit D labels (fun j => (enum j).left)
      (fun j => (enum j).right) c ha hb hsum hc s hs hlim
  let cActual : ComplementaryGap E→ℝ := fun g => c (enum.symm g)
  have hprod (z : ℂ) :
      infiniteCriticalDifferential (fun j => (enum j).left) (fun j => (enum j).right) c z=
        spectralCriticalDifferential cActual z := by
    have heq := enum.tsum_eq (fun g => (Complex.log (z-(cActual g : ℂ))-
      (Complex.log (z-(g.left : ℂ))+Complex.log (z-(g.right : ℂ)))/2))
    simp only [cActual,Equiv.symm_apply_apply] at heq
    unfold infiniteCriticalDifferential spectralCriticalDifferential
    rw [heq]
  have hmass : (∑'j : ℕ, ((enum j).right-(enum j).left))=
      ∑'g : ComplementaryGap E, g.width := enum.tsum_eq (fun g => g.width)
  refine ⟨cActual,F,?_,hF,?_,hinj,hquad,?_,?_,?_,
    tendsto_spectralPullback_negative_div_sqrt hbound⟩
  · intro g
    simpa only [cActual,Equiv.apply_symm_apply] using hc (enum.symm g)
  · intro z hz
    rw [← hprod z]
    exact hder z hz
  · simpa only [hmass] using hbound
  · intro x hx
    exact tendsto_im_spectralMap_zero_at_original_boundary hE (fun n => D (s (t n)))
      (fun n => hbudget (s (t n))) (fun n => hsubset (s (t n))) hk hk1 (hd x hx) hθconv
  · apply tendsto_infinitePickLift_origin_of_actual_modulus hE (fun n => D (s (t n)))
      (fun n => hbudget (s (t n))) (fun n => hsubset (s (t n))) hk hk1 _ hconv
    simpa only [zero_sub,zero_add] using hd 0 hmin.1

#print axioms labeled_prefix_bands_contains_original
#print axioms exists_actual_spectral_map_with_boundary_decay

end Cantor.InverseSpectral.Realization.Boundary
