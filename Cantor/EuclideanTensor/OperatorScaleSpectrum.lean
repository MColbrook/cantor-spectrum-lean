module

public import Cantor.EuclideanTensor.OperatorScale

/-! Exact bounded-resolvent spectral scaling, with no spectral oracle. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isResolventAt_complex_scale (A : H→ₗ.[ℂ]H) {c z : ℂ} (hc : c≠0)
    {R : H→L[ℂ]H} (h : Cantor.Operators.IsResolventAt A z R) :
    Cantor.Operators.IsResolventAt (c • A) (c*z) (c⁻¹ • R) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    change c⁻¹ • R y ∈ (c • A).domain
    rw [LinearPMap.smul_domain]
    exact A.domain.smul_mem c⁻¹ (h.mem_domain y)
  · intro y
    change (c*z) • (c⁻¹ • R y)-c • A ⟨c⁻¹ • R y,_⟩=y
    have hlin : A ⟨c⁻¹ • R y,_⟩=c⁻¹ • A ⟨R y,h.mem_domain y⟩ :=
      map_smul A.toFun c⁻¹ ⟨R y,h.mem_domain y⟩
    rw [hlin,smul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]
    have heq : c*z*c⁻¹=z := by field_simp
    rw [heq]
    exact h.smul_sub_apply y
  · intro x
    have hx : x.1 ∈ A.domain := by simpa only [LinearPMap.smul_domain] using x.2
    change c⁻¹ • R ((c*z) • x.1-c • A ⟨x.1,hx⟩)=x.1
    rw [show (c*z) • x.1-c • A ⟨x.1,hx⟩=c • (z • x.1-A ⟨x.1,hx⟩) by module]
    rw [map_smul,smul_smul,inv_mul_cancel₀ hc,one_smul]
    exact h.apply_smul_sub ⟨x.1,hx⟩

theorem exists_resolvent_complex_scale_iff (A : H→ₗ.[ℂ]H) {c z : ℂ} (hc : c≠0) :
    (∃ R : H→L[ℂ]H,Cantor.Operators.IsResolventAt (c • A) (c*z) R) ↔
      ∃ R : H→L[ℂ]H,Cantor.Operators.IsResolventAt A z R := by
  constructor
  · rintro ⟨R,hR⟩
    have h := isResolventAt_complex_scale (c • A) (c:=c⁻¹) (inv_ne_zero hc) hR
    refine ⟨c • R,?_⟩
    simpa only [inv_inv,smul_smul,←mul_assoc,inv_mul_cancel₀ hc,one_mul,one_smul] using! h
  · rintro ⟨R,hR⟩
    exact ⟨c⁻¹ • R,isResolventAt_complex_scale A hc hR⟩

theorem mem_realSpectrum_real_scale_mul (A : H→ₗ.[ℂ]H) {a : ℝ} (ha : a≠0) (x : ℝ) :
    a*x ∈ ((a:ℂ) • A).realSpectrum ↔ x ∈ A.realSpectrum := by
  rw [←Cantor.Operators.realSpectrum_eq_canonical,←Cantor.Operators.realSpectrum_eq_canonical]
  change (¬∃ R,Cantor.Operators.IsResolventAt ((a:ℂ) • A) ((a*x:ℝ):ℂ) R) ↔
    ¬∃ R,Cantor.Operators.IsResolventAt A (x:ℂ) R
  rw [Complex.ofReal_mul]
  exact not_congr (exists_resolvent_complex_scale_iff A (by exact_mod_cast ha))

theorem realSpectrum_real_scale (A : H→ₗ.[ℂ]H) {a : ℝ} (ha : a≠0) :
    ((a:ℂ) • A).realSpectrum=(fun t : ℝ=>a*t) '' A.realSpectrum := by
  ext x
  constructor
  · intro hx
    have heq : a*(x/a)=x := by field_simp
    exact ⟨x/a,(mem_realSpectrum_real_scale_mul A ha (x/a)).mp (heq.symm ▸ hx),heq⟩
  · rintro ⟨y,hy,rfl⟩
    exact (mem_realSpectrum_real_scale_mul A ha y).mpr hy

#print axioms isResolventAt_complex_scale
#print axioms realSpectrum_real_scale

end Cantor.EuclideanTensor
