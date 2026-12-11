module

public import Cantor.InverseSpectral.Realization.CriticalPrimitiveCompactness
public import Cantor.InverseSpectral.FinitePickNormalization

/-! # Constructed infinite Pick lift with the actual spectral normalization

The exact finite representing measures give a gap-budget bound relative
to the identity. Montel constructs an actual holomorphic lift limit with
that same bound, positive imaginary part, and purely imaginary values on
the imaginary axis. Its leading coefficient on that axis is proved to be
one; no normalization constant or limiting map is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane TauCeti MeasureTheory
open scoped BigOperators Topology

namespace FiniteGapData

theorem finitePickLift_im_ge {n : ℕ} (D : FiniteGapData n) {w : ℂ} (hw : 0<w.im) :
    w.im≤(D.finitePickLift w).im := by
  obtain ⟨mu,hfinite,hmass,hbudget,hrep⟩ := D.exists_finitePickLift_exact_representation
  letI : IsFiniteMeasure mu := hfinite
  rw [hrep w hw,Complex.add_im,im_resolventTransform]
  have hnonneg : 0≤∫x : ℝ, w.im/((x-w.re)^2+w.im^2) ∂mu :=
    integral_nonneg (fun _ => div_nonneg hw.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  linarith

end FiniteGapData

theorem isLocallyBoundedOn_finitePickLift {k : ℕ→ℕ}
    (D : ∀n, FiniteGapData (k n)) {G : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G) :
    IsLocallyBoundedOn (fun n => (D n).finitePickLift) upperHalfPlaneSet := by
  rw [isLocallyBoundedOn_def]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0,fun _ _ hz => False.elim hz⟩
  obtain ⟨z0,hz0,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨z1,hz1,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hG0 : 0≤G := (Finset.sum_nonneg
    (fun j _ => (sub_pos.mpr ((D 0).width_pos j)).le)).trans (hG 0)
  refine ⟨G/(2*z0.im)+‖z1‖,fun n z hz => ?_⟩
  calc
    ‖(D n).finitePickLift z‖ = ‖((D n).finitePickLift z-z)+z‖ := by congr 1; ring
    _ ≤ ‖(D n).finitePickLift z-z‖+‖z‖ := norm_add_le _ _
    _ ≤ G/(2*z.im)+‖z1‖ := add_le_add ((D n).norm_finitePickLift_sub_id_le (hG n) (hKsub hz)) (hmax hz)
    _ ≤ G/(2*z0.im)+‖z1‖ := add_le_add
      (div_le_div_of_nonneg_left hG0 (mul_pos (by norm_num : (0:ℝ)<2) (hKsub hz0))
        (show 2*z0.im≤2*z.im from mul_le_mul_of_nonneg_left (hmin hz) (by norm_num))) le_rfl

theorem exists_actual_infinitePickLift_limit {k : ℕ→ℕ}
    (D : ∀n, FiniteGapData (k n)) {G : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G) :
    ∃s : ℕ→ℕ, ∃F : ℂ→ℂ, StrictMono s ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s n)).finitePickLift) F atTop upperHalfPlaneSet ∧
      (∀w∈upperHalfPlaneSet, w.im≤(F w).im) ∧
      (∀w∈upperHalfPlaneSet, ‖F w-w‖≤G/(2*w.im)) ∧
      (∀y : ℝ, 0<y → (F ((y:ℂ)*I)).re=0) := by
  obtain ⟨s,F,hs,hF,hconv⟩ := montel isOpen_upperHalfPlaneSet
    (fun n => (D n).differentiableOn_finitePickLift)
    (isLocallyBoundedOn_finitePickLift D hG)
  refine ⟨s,F,hs,hF,hconv,?_,?_,?_⟩
  · intro w hw
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at hw).im
      (Eventually.of_forall (fun n => (D (s n)).finitePickLift_im_ge hw))
  · intro w hw
    exact le_of_tendsto ((hconv.tendsto_at hw).sub_const w).norm
      (Eventually.of_forall (fun n => (D (s n)).norm_finitePickLift_sub_id_le (hG (s n)) hw))
  · intro y hy
    have hw : (y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
    exact tendsto_nhds_unique (hconv.tendsto_at hw).re
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
        ((D (s n)).finitePickLift_imaginary_re_zero y).symm)))

theorem tendsto_infinitePickLift_div_imaginary {F : ℂ→ℂ} {G : ℝ}
    (hbound : ∀w∈upperHalfPlaneSet, ‖F w-w‖≤G/(2*w.im)) :
    Tendsto (fun y : ℝ => F ((y:ℂ)*I)/((y:ℂ)*I)) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun y : ℝ => G/2*y⁻¹*y⁻¹) atTop (𝓝 0) := by
    have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => G/2) atTop (𝓝 (G/2))).mul hi).mul hi
  have hzero : Tendsto (fun y : ℝ => F ((y:ℂ)*I)/((y:ℂ)*I)-1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyc : (y:ℂ)*I≠0 := mul_ne_zero (by exact_mod_cast hy.ne') I_ne_zero
    have hrewrite : F ((y:ℂ)*I)/((y:ℂ)*I)-1=(F ((y:ℂ)*I)-(y:ℂ)*I)/((y:ℂ)*I) := by
      field_simp
    rw [hrewrite,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,norm_I,mul_one]
    calc
      _ ≤ (G/(2*y))/y := div_le_div_of_nonneg_right
        (by simpa using hbound ((y:ℂ)*I) (by simpa using hy)) hy.le
      _ = _ := by field_simp
  simpa only [sub_add_cancel,zero_add] using hzero.add_const 1

#print axioms FiniteGapData.finitePickLift_im_ge
#print axioms isLocallyBoundedOn_finitePickLift
#print axioms exists_actual_infinitePickLift_limit
#print axioms tendsto_infinitePickLift_div_imaginary

end Cantor.InverseSpectral.Realization
