module

public import Cantor.AlmostPeriodic

/-!
# Elementary operations on almost-periodic potentials

These are the actual uniform-norm invariances used in normalization and in
the transition-energy scaling discussion. No spectral scaling is asserted.
-/

@[expose] public section

namespace Cantor

open Filter
open scoped Topology BigOperators BoundedContinuousFunction

section Constants

variable {E : Type*} [NormedAddCommGroup E]

theorem bohrAlmostPeriodic_const (c : ℝ) :
    BohrAlmostPeriodic (BoundedContinuousFunction.const E c) := by
  intro delta hdelta
  refine ⟨1,by norm_num,?_⟩
  intro x
  have heq : bcfTranslate x (BoundedContinuousFunction.const E c) =
      BoundedContinuousFunction.const E c := by ext y; rfl
  refine ⟨x,by simp,?_⟩
  rw [heq,sub_self,norm_zero]
  exact hdelta

theorem BohrAlmostPeriodic.add_const {f : E →ᵇ ℝ} (hf : BohrAlmostPeriodic f) (c : ℝ) :
    BohrAlmostPeriodic (f+BoundedContinuousFunction.const E c) := by
  intro delta hdelta
  obtain ⟨R,hR,hperiods⟩ := hf delta hdelta
  refine ⟨R,hR,?_⟩
  intro x
  obtain ⟨tau,htau,hsmall⟩ := hperiods x
  have heq : bcfTranslate tau (f+BoundedContinuousFunction.const E c)-
      (f+BoundedContinuousFunction.const E c) = bcfTranslate tau f-f := by
    ext y
    simp [bcfTranslate]
  exact ⟨tau,htau,by rwa [heq]⟩

theorem BohrAlmostPeriodic.sub_const {f : E →ᵇ ℝ} (hf : BohrAlmostPeriodic f) (c : ℝ) :
    BohrAlmostPeriodic (f-BoundedContinuousFunction.const E c) := by
  have h := hf.add_const (-c)
  have heq : f-BoundedContinuousFunction.const E c =
      f+BoundedContinuousFunction.const E (-c) := by
    ext x
    simp only [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.const_apply]
    ring
  rwa [heq]

theorem BohrAlmostPeriodic.smul {f : E →ᵇ ℝ} (hf : BohrAlmostPeriodic f) (c : ℝ) :
    BohrAlmostPeriodic (c • f) := by
  intro delta hdelta
  have hden : 0 < |c|+1 := by positivity
  have heps : 0 < delta/(|c|+1) := div_pos hdelta hden
  obtain ⟨R,hR,hperiods⟩ := hf (delta/(|c|+1)) heps
  refine ⟨R,hR,?_⟩
  intro x
  obtain ⟨tau,htau,hsmall⟩ := hperiods x
  have heq : bcfTranslate tau (c • f)-c • f = c • (bcfTranslate tau f-f) := by
    ext y
    simp [bcfTranslate, mul_sub]
  have hnorm : ‖bcfTranslate tau (c • f)-c • f‖ < delta := by
    rw [heq,norm_smul,Real.norm_eq_abs]
    have hnonneg := norm_nonneg (bcfTranslate tau f-f)
    have hmul : (|c|+1)*‖bcfTranslate tau f-f‖ < delta := by
      have h := (lt_div_iff₀ hden).mp hsmall
      nlinarith
    nlinarith
  exact ⟨tau,htau,hnorm⟩

end Constants

theorem LimitPeriodic.sub_const {f : ℝ →ᵇ ℝ} (hf : LimitPeriodic f) (c : ℝ) :
    LimitPeriodic (f-BoundedContinuousFunction.const ℝ c) := by
  obtain ⟨F,hlim,hperiods⟩ := hf
  refine ⟨fun n => F n-BoundedContinuousFunction.const ℝ c,
    hlim.sub tendsto_const_nhds,?_⟩
  intro n
  obtain ⟨T,hT,hp⟩ := hperiods n
  refine ⟨T,hT,?_⟩
  intro x
  change F n (x+T)-c=F n x-c
  rw [hp x]

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compose with the actual scalar dilation of the input space. -/
noncomputable def bcfDilate (a : ℝ) (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  f.compContinuous ⟨fun x => a • x, continuous_const.smul continuous_id⟩

@[simp] theorem bcfDilate_apply (a : ℝ) (f : E →ᵇ ℝ) (x : E) :
    bcfDilate a f x = f (a • x) := rfl

theorem norm_bcfDilate_le (a : ℝ) (f : E →ᵇ ℝ) : ‖bcfDilate a f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_compContinuous_le ..

theorem bcfDilate_inv {a : ℝ} (ha : a ≠ 0) (f : E →ᵇ ℝ) :
    bcfDilate a⁻¹ (bcfDilate a f) = f := by
  ext x
  simp [bcfDilate,smul_smul,ha]

/-- Surjectivity of a nonzero scalar input dilation preserves the true uniform
norm exactly. -/
theorem norm_bcfDilate {a : ℝ} (ha : a ≠ 0) (f : E →ᵇ ℝ) :
    ‖bcfDilate a f‖ = ‖f‖ := by
  apply le_antisymm (norm_bcfDilate_le a f)
  have h := norm_bcfDilate_le a⁻¹ (bcfDilate a f)
  rwa [bcfDilate_inv ha] at h

theorem bcfDilate_translate_sub (a : ℝ) (tau : E) (f : E →ᵇ ℝ) :
    bcfTranslate tau (bcfDilate a f)-bcfDilate a f =
      bcfDilate a (bcfTranslate (a • tau) f-f) := by
  ext x
  simp [bcfTranslate,bcfDilate,smul_add]

theorem BohrAlmostPeriodic.dilate {a : ℝ} (ha : a ≠ 0) {f : E →ᵇ ℝ}
    (hf : BohrAlmostPeriodic f) : BohrAlmostPeriodic (bcfDilate a f) := by
  intro delta hdelta
  obtain ⟨R,hR,hperiods⟩ := hf delta hdelta
  have hinv : 0 < |a⁻¹| := abs_pos.mpr (inv_ne_zero ha)
  refine ⟨|a⁻¹| * R,mul_pos hinv hR,?_⟩
  intro x
  obtain ⟨tau,htau,hsmall⟩ := hperiods (a • x)
  have hdist : dist (a⁻¹ • tau) x ≤ |a⁻¹| * R := by
    have heq : a⁻¹ • tau-x = a⁻¹ • (tau-a • x) := by
      simp [smul_sub,smul_smul,ha]
    rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using htau) hinv.le
  have hnorm : ‖bcfTranslate (a⁻¹ • tau) (bcfDilate a f)-bcfDilate a f‖ < delta := by
    rw [bcfDilate_translate_sub]
    apply (norm_bcfDilate_le a _).trans_lt
    simpa only [smul_smul,mul_inv_cancel₀ ha,one_smul] using hsmall
  exact ⟨a⁻¹ • tau,hdist,hnorm⟩

/-- The actual uniform-norm identity for the source's positive-energy scaling. -/
theorem scaled_dilation_norm {L : ℝ} (hL : 0 < L) (f : E →ᵇ ℝ) :
    ‖L • bcfDilate (Real.sqrt L) f‖ = L*‖f‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL,norm_bcfDilate (Real.sqrt_pos.mpr hL).ne']

end Dilation

#print axioms bohrAlmostPeriodic_const
#print axioms BohrAlmostPeriodic.add_const
#print axioms BohrAlmostPeriodic.sub_const
#print axioms BohrAlmostPeriodic.smul
#print axioms LimitPeriodic.sub_const
#print axioms bcfDilate_apply
#print axioms norm_bcfDilate_le
#print axioms bcfDilate_inv
#print axioms norm_bcfDilate
#print axioms bcfDilate_translate_sub
#print axioms BohrAlmostPeriodic.dilate
#print axioms scaled_dilation_norm

end Cantor
