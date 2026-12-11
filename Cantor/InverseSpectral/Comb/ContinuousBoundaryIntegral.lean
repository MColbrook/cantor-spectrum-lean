module

public import Cantor.InverseSpectral.Comb.BoundaryPlateau
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Actual compact-test boundary convergence on the half-plane

Continuity on the closed half-plane bounds the actual function on the
compact vertical strip over the test-function support. Dominated
convergence gives the boundary integral, without any boundedness
assumption on the entire half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open scoped Topology CompactlySupported

theorem tendsto_compact_test_boundary_integral {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) (phi : C_c(ℝ,ℝ)) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, phi x*(F ((x:ℂ)+(y:ℂ)*I)).im)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, phi x*(F (x:ℂ)).im)) := by
  let K : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℂ)*I) ''
    (tsupport phi ×ˢ Icc (0:ℝ) 1)
  have hK : IsCompact K :=
    (phi.hasCompactSupport.isCompact.prod isCompact_Icc).image (by fun_prop)
  have hsub : K ⊆ {z : ℂ | 0 ≤ z.im} := by
    rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change 0 ≤ ((x:ℂ)+(y:ℂ)*I).im
    simpa using hy.1
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn (hFc.mono hsub)
  obtain ⟨M,hM⟩ := hFK.isBounded.exists_norm_le
  let B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) (x : ℝ) :
      ‖phi x*(F ((x:ℂ)+(y:ℂ)*I)).im‖ ≤ B*|phi x| := by
    by_cases hx : phi x = 0
    · simp [hx]
    · have hxs : x ∈ tsupport phi := subset_closure hx
      have hzin : (x:ℂ)+(y:ℂ)*I ∈ K := ⟨(x,y),⟨hxs,hy.1.le,hy.2⟩,rfl⟩
      have hn : |(F ((x:ℂ)+(y:ℂ)*I)).im| ≤ B :=
        (Complex.abs_im_le_norm _).trans ((hM _ ⟨_,hzin,rfl⟩).trans (le_max_left M 0))
      rw [Real.norm_eq_abs,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (phi x))]
  have hpoint (x : ℝ) : Tendsto (fun y : ℝ => phi x*(F ((x:ℂ)+(y:ℂ)*I)).im)
      (𝓝[>] 0) (𝓝 (phi x*(F (x:ℂ)).im)) := by
    have hpath : Tendsto (fun y : ℝ => (x:ℂ)+(y:ℂ)*I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (x:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have ht := (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (ht.mul_const I).const_add (x:ℂ)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change 0 ≤ ((x:ℂ)+(y:ℂ)*I).im
        simpa using (le_of_lt (show 0 < y from hy))
    exact ((Complex.continuous_im.tendsto _).comp
      ((hFc (x:ℂ) (by simp)).tendsto.comp hpath)).const_mul (phi x)
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => B*|phi x|)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hc : Continuous (fun x : ℝ => F ((x:ℂ)+(y:ℂ)*I)) :=
      hFc.comp_continuous (by fun_prop) (by
        intro x
        change 0 ≤ ((x:ℂ)+(y:ℂ)*I).im
        simpa using (le_of_lt (show 0 < y from hy)))
    exact (phi.continuous.mul (Complex.continuous_im.comp hc)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
    exact Eventually.of_forall (hbound y hy)
  · exact (phi.continuous.integrable_of_hasCompactSupport phi.hasCompactSupport).norm.const_mul B
  · exact Eventually.of_forall hpoint

#print axioms tendsto_compact_test_boundary_integral

end Cantor.InverseSpectral.Comb
