module

public import Cantor.InverseSpectral.HomogeneousPW.FiniteBandIntervals
public import Cantor.InverseSpectral.HomogeneousPW.PerronBudget
public import TauCeti.Analysis.PDE.Perron.Continuum
public import TauCeti.Analysis.Convex.Topology

/-! # Genuine boundary regularity of bounded finite Denjoy domains

Every finite spectral band point belongs to a nondegenerate boundary
continuum. At the outer circle a radial exterior segment supplies the
continuum. Canonical planar continuum barriers therefore apply to the
actual ball minus the real finite-band set. The radial construction is
adapted from TauCeti's ball-minus-segment Dirichlet theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def complexFiniteBands : Set ℂ := {z | z.im=0 ∧ z.re∈D.finiteBands}

def boundedDenjoyDomain (R : ℝ) : Set ℂ := ball 0 R\D.complexFiniteBands

theorem isClosed_complexFiniteBands : IsClosed D.complexFiniteBands :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (D.isClosed_finiteBands.preimage Complex.continuous_re)

theorem isOpen_boundedDenjoyDomain (R : ℝ) : IsOpen (D.boundedDenjoyDomain R) :=
  isOpen_ball.sdiff D.isClosed_complexFiniteBands

theorem isBounded_boundedDenjoyDomain (R : ℝ) : IsBounded (D.boundedDenjoyDomain R) :=
  isBounded_ball.subset sdiff_subset

theorem exists_boundary_continuum_of_mem {ξ : ℂ} (hξ : ξ∈D.complexFiniteBands) :
    ∃K : Set ℂ,IsPreconnected K ∧ IsBounded K ∧ ξ∈K ∧
      (∃η∈K,η≠ξ) ∧ K⊆D.complexFiniteBands := by
  obtain ⟨a,b,hab,hxab,hsub⟩ := D.finiteBands_local_interval hξ.2
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hξreal : (ξ.re:ℂ)=ξ := by simpa only [hξ.1,ofReal_zero,zero_mul,add_zero] using Complex.re_add_im ξ
  have hinc : K⊆D.complexFiniteBands := by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨by simp,by simpa only [ofReal_re] using hsub hx⟩
  refine ⟨K,(convex_Icc a b).isPreconnected.image _ Complex.continuous_ofReal.continuousOn,
    (isCompact_Icc.image Complex.continuous_ofReal).isBounded,
    ⟨ξ.re,hxab,hξreal⟩,?_,hinc⟩
  by_cases ha : (a:ℂ)=ξ
  · refine ⟨b,⟨b,⟨hab.le,le_rfl⟩,rfl⟩,?_⟩
    rw [←ha]
    exact_mod_cast hab.ne'
  · exact ⟨a,⟨a,⟨le_rfl,hab.le⟩,rfl⟩,ha⟩

theorem boundedDenjoyDomain_barriers (R : ℝ) :
    ∀ξ∈frontier (D.boundedDenjoyDomain R),∃w,IsBarrier (D.boundedDenjoyDomain R) ξ w := by
  intro ξ hξ
  have hΩ := D.isOpen_boundedDenjoyDomain R
  rw [hΩ.frontier_eq] at hξ
  obtain ⟨hξcl,hξΩ⟩ := hξ
  by_cases hξR : ξ∈ball (0:ℂ) R
  · have hξK : ξ∈D.complexFiniteBands := by_contra fun hn=>hξΩ ⟨hξR,hn⟩
    obtain ⟨K,hKc,hKb,hξK,⟨η,hηK,hηξ⟩,hKsub⟩ := D.exists_boundary_continuum_of_mem hξK
    exact exists_isBarrier_of_isPreconnected Complex.finrank_real_complex hΩ hKc hKb hξK hηK hηξ
      (disjoint_left.mpr fun z hz hzΩ=>hzΩ.2 (hKsub hz))
  · have hR : dist ξ (0:ℂ)=R := le_antisymm
      (mem_closedBall.mp (closure_mono sdiff_subset |>.trans closure_ball_subset_closedBall <| hξcl))
      (not_lt.mp hξR)
    have hξ0 : ξ≠0 := by
      intro heq
      obtain ⟨x,hx⟩ := closure_nonempty_iff.mp ⟨ξ,hξcl⟩
      exact (dist_nonneg.trans_lt (mem_ball.mp hx.1)).ne' (by simpa [heq] using hR.symm)
    have hdis : Disjoint (segment ℝ ξ (ξ+ξ)) (D.boundedDenjoyDomain R) := by
      apply disjoint_left.mpr
      intro y hy hyΩ
      rw [segment_eq_image'] at hy
      obtain ⟨θ,⟨hθ0,_⟩,rfl⟩ := hy
      apply (not_lt.mpr (show R≤dist (ξ+θ • (ξ+ξ-ξ)) (0:ℂ) from ?_)) (mem_ball.mp hyΩ.1)
      have heq : ξ+θ • (ξ+ξ-ξ)=(1+θ) • ξ := by module
      rw [heq,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      rw [dist_zero_right] at hR
      nlinarith [norm_nonneg ξ]
    exact exists_isBarrier_of_isPreconnected Complex.finrank_real_complex hΩ
      (convex_segment ξ (ξ+ξ)).isPreconnected (isCompact_segment ℝ ξ (ξ+ξ)).isBounded
      (left_mem_segment ℝ ξ (ξ+ξ)) (right_mem_segment ℝ ξ (ξ+ξ)) (by simpa using hξ0) hdis

theorem exists_boundedDenjoy_harmonic_extension (R : ℝ) {g : ℂ→ℝ}
    (hg : ContinuousOn g (frontier (D.boundedDenjoyDomain R))) :
    ∃u,HarmonicOnNhd u (D.boundedDenjoyDomain R) ∧
      ContinuousOn u (closure (D.boundedDenjoyDomain R)) ∧
      EqOn u g (frontier (D.boundedDenjoyDomain R)) :=
  exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) (D.boundedDenjoyDomain_barriers R) hg

#print axioms exists_boundary_continuum_of_mem
#print axioms boundedDenjoyDomain_barriers
#print axioms exists_boundedDenjoy_harmonic_extension

end Cantor.InverseSpectral.Realization.FiniteGapData
