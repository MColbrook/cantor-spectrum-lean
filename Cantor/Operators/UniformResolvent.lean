module

public import Cantor.Operators.Perturbation
public import Cantor.Operators.ScalarResolventDisk
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import all Mathlib.Basic.Complex.Basic

/-!
# Actual norm-resolvent continuity under uniform potential limits

The second resolvent identity is proved on the exact common partial-operator
domain. Canonical self-adjoint off-real estimates and the actual multiplication
norm bound give norm-resolvent convergence and convergence of the actual
scalar Carathéodory functions. No supplied resolvent-convergence hypothesis
or native execution supports these results.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Filter Metric Set TauCeti
open scoped BoundedContinuousFunction Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem resolvent_vadd_sub (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) {z : ℂ}
    (hzA : z∈A.resolventSet) (hzB : z∈(B.toLinearMap +ᵥ A).resolventSet) :
    (B.toLinearMap +ᵥ A).resolvent z-A.resolvent z =
      (B.toLinearMap +ᵥ A).resolvent z*B*A.resolvent z := by
  let C := B.toLinearMap +ᵥ A
  ext f
  let x : A.domain := ⟨A.resolvent z f,LinearPMap.resolvent_mem_domain hzA f⟩
  have hx := LinearPMap.smul_sub_apply_resolvent hzA f
  have hcancel := LinearPMap.resolvent_smul_sub_apply hzB x
  change C.resolvent z (z • (A.resolvent z f)-(B (A.resolvent z f)+A x))=
    A.resolvent z f at hcancel
  have hinput : z • (A.resolvent z f)-(B (A.resolvent z f)+A x)=
      f-B (A.resolvent z f) := by
    calc
      _ = (z • (A.resolvent z f)-A x)-B (A.resolvent z f) := by abel
      _ = _ := by rw [hx]
  rw [hinput,map_sub] at hcancel
  change C.resolvent z f-A.resolvent z f=C.resolvent z (B (A.resolvent z f))
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using sub_eq_iff_eq_add.mp hcancel)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem norm_schrodinger_resolvent_sub_le (V W : E →ᵇ ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(schrodinger W).resolvent z-(schrodinger V).resolvent z‖ ≤
      |z.im|⁻¹^2*‖W-V‖ := by
  have hV := (schrodinger_isSelfAdjoint E V).mem_resolventSet_of_im_ne_zero hz
  have hW := (schrodinger_isSelfAdjoint E W).mem_resolventSet_of_im_ne_zero hz
  have hB : z∈((potentialOp (W-V)).toLinearMap +ᵥ schrodinger V).resolventSet := by
    rwa [← schrodinger_eq_bounded_perturbation W V]
  have hid := resolvent_vadd_sub (schrodinger V) (potentialOp (W-V)) hV hB
  rw [← schrodinger_eq_bounded_perturbation W V] at hid
  rw [hid]
  calc
    _ ≤ ‖(schrodinger W).resolvent z‖*‖potentialOp (W-V)‖*‖(schrodinger V).resolvent z‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |z.im|⁻¹*‖W-V‖*|z.im|⁻¹ := by
      gcongr
      · exact (schrodinger_isSelfAdjoint E W).norm_resolvent_le hz
      · exact potentialOp_norm_le (W-V)
      · exact (schrodinger_isSelfAdjoint E V).norm_resolvent_le hz
    _ = _ := by ring

theorem tendsto_schrodinger_resolvent {V : E →ᵇ ℝ} {W : ℕ → E →ᵇ ℝ}
    (hlim : Tendsto W atTop (𝓝 V)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n => (schrodinger (W n)).resolvent z) atTop (𝓝 ((schrodinger V).resolvent z)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_schrodinger_resolvent_sub_le E V (W n) hz)
  simpa only [sub_self,norm_zero,mul_zero] using
    (tendsto_const_nhds.mul (hlim.sub_const V).norm)

theorem tendsto_scalarResolventDisk {V : E →ᵇ ℝ} {W : ℕ → E →ᵇ ℝ}
    (hlim : Tendsto W atTop (𝓝 V)) (v : L2Space E)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    Tendsto (fun n => scalarResolventDisk (schrodinger (W n))
      (schrodinger_isSelfAdjoint E (W n)) v w) atTop
      (𝓝 (scalarResolventDisk (schrodinger V) (schrodinger_isSelfAdjoint E V) v w)) := by
  have hz : cayleyFromDisk w∈UpperHalfPlane.upperHalfPlaneSet :=
    bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
  have hR := tendsto_schrodinger_resolvent E hlim (ne_of_gt hz)
  have hscalar : ∀ U : E →ᵇ ℝ,
      scalarResolventDisk (schrodinger U) (schrodinger_isSelfAdjoint E U) v w=
        Complex.I*⟪v,(schrodinger U).resolvent (cayleyFromDisk w) v⟫_ℂ := by
    intro U
    rw [scalarResolventDisk,← (schrodinger_isSelfAdjoint E U).neg_inner_resolvent_apply_eq_resolventTransform
        ((schrodinger_isSelfAdjoint E U).mem_resolventSet_of_im_ne_zero (ne_of_gt hz)) v]
    ring
  simp_rw [hscalar]
  have hvec := (ContinuousLinearMap.apply ℂ (L2Space E) v).continuous.tendsto _ |>.comp hR
  exact tendsto_const_nhds.mul (tendsto_const_nhds.inner hvec)

end Cantor.Operators

#print axioms Cantor.Operators.resolvent_vadd_sub
#print axioms Cantor.Operators.norm_schrodinger_resolvent_sub_le
#print axioms Cantor.Operators.tendsto_schrodinger_resolvent
#print axioms Cantor.Operators.tendsto_scalarResolventDisk
