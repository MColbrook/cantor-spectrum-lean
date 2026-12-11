module

public import Cantor.InverseSpectral.HomogeneousPW.BoundaryLogHarmonic

/-! # An actual logarithmic contraction barrier from real boundary density

The barrier is a literal logarithmic integral. The global upper bound and
the far-field sign avoid any assumption that the potential is continuous
on its real carrier. The constants depend only on the boundary-density
constant. Reused logarithmic bathtub and harmonic-integral proofs are by
the separate HomogeneousPW development, with canonical Tau Ceti kernels.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW

def densityBarrierDenominator (kappa : ℝ) : ℝ := 1+Real.log (8/kappa)

def densityBarrier (A : Set ℝ) (r kappa : ℝ) (z : ℂ) : ℝ :=
  (Real.log (4*r)-boundaryLogPotential A z)/densityBarrierDenominator kappa

theorem densityBarrierDenominator_pos {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1) :
    0<densityBarrierDenominator kappa := by
  have hr : 1<8/kappa := (lt_div_iff₀ hk).mpr (by linarith)
  have hl := Real.log_pos hr
  dsimp only [densityBarrierDenominator]
  linarith

variable {A : Set ℝ} (hA : MeasurableSet A) {c r kappa : ℝ}
  (hr : 0<r) (hk : 0<kappa) (hk1 : kappa≤1)
  (hsub : A⊆Icc (c-r) (c+r)) (hmass : kappa*r≤volume.real A)

include hA hr hk hk1 hsub hmass

theorem densityBarrier_le_one (z : ℂ) : densityBarrier A r kappa z≤1 := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-r) (c+r))).isBounded.subset hsub
  have hm : 0<volume.real A := (mul_pos hk hr).trans_le hmass
  have hlower := boundaryLogPotential_lower hA hb hm z
  have hlogmass : Real.log (kappa*r/2)≤Real.log (volume.real A/2) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hmass (by norm_num))
  have hlog : Real.log (4*r)-Real.log (kappa*r/2)=Real.log (8/kappa) := by
    rw [← Real.log_div (by positivity : 4*r≠0) (by positivity : kappa*r/2≠0)]
    congr 1
    field_simp
    ring
  rw [densityBarrier,div_le_iff₀ (densityBarrierDenominator_pos hk hk1),one_mul]
  dsimp only [densityBarrierDenominator]
  linarith

theorem densityBarrier_inner_lower {z : ℂ} (hz : ‖z-(c:ℂ)‖≤r) :
    Real.log 2/densityBarrierDenominator kappa≤densityBarrier A r kappa z := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-r) (c+r))).isBounded.subset hsub
  have hm : 0<volume.real A := (mul_pos hk hr).trans_le hmass
  have hpot := boundaryLogPotential_le_log_of_distance_le hA hb hm (by positivity : 0<2*r)
    (z:=z) (fun x hx => by
      have hxt : ‖(x:ℂ)-(c:ℂ)‖≤r := by
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hsub hx).1],by linarith [(hsub hx).2]⟩
      have htri := norm_add_le (z-(c:ℂ)) ((c:ℂ)-(x:ℂ))
      rw [sub_add_sub_cancel,norm_sub_rev (c:ℂ) (x:ℂ)] at htri
      linarith)
  have hlog : Real.log (4*r)-Real.log (2*r)=Real.log 2 := by
    rw [← Real.log_div (by positivity : 4*r≠0) (by positivity : 2*r≠0)]
    congr 1
    field_simp
    ring
  apply div_le_div_of_nonneg_right _ (densityBarrierDenominator_pos hk hk1).le
  linarith

theorem densityBarrier_far_nonpos {z : ℂ} (hz : 5*r≤‖z-(c:ℂ)‖) :
    densityBarrier A r kappa z≤0 := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-r) (c+r))).isBounded.subset hsub
  have hm : 0<volume.real A := (mul_pos hk hr).trans_le hmass
  have hpot := log_lower_le_boundaryLogPotential hA hb hm (by positivity : 0<4*r)
    (z:=z) (fun x hx => by
      have hxt : ‖(x:ℂ)-(c:ℂ)‖≤r := by
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hsub hx).1],by linarith [(hsub hx).2]⟩
      have htri := norm_add_le (z-(x:ℂ)) ((x:ℂ)-(c:ℂ))
      rw [sub_add_sub_cancel] at htri
      linarith)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpot) (densityBarrierDenominator_pos hk hk1).le

omit hr hk hk1 hsub hmass in
theorem densityBarrier_harmonic (hb : IsBounded A) (r kappa : ℝ) :
    HarmonicOnNhd (densityBarrier A r kappa) (Complex.ofReal '' closure A)ᶜ := by
  have hnum := (harmonicOnNhd_const (Real.log (4*r))).sub (boundaryLogPotential_harmonic hA hb)
  have heq : densityBarrier A r kappa=
      (densityBarrierDenominator kappa)⁻¹ • (fun z => Real.log (4*r)-boundaryLogPotential A z) := by
    funext z
    simp only [densityBarrier,Pi.smul_apply,smul_eq_mul]
    rw [div_eq_mul_inv,mul_comm]
  rw [heq]
  exact hnum.const_smul

omit hA hr hsub hmass in
theorem densityBarrier_contraction_mem_Ioo :
    1-Real.log 2/densityBarrierDenominator kappa∈Ioo (0 : ℝ) 1 := by
  have hden := densityBarrierDenominator_pos hk hk1
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hrat : (2 : ℝ)<8/kappa := (lt_div_iff₀ hk).mpr (by linarith)
  have hlog : Real.log 2<Real.log (8/kappa) := Real.log_lt_log (by norm_num) hrat
  have hlt : Real.log 2<densityBarrierDenominator kappa := by
    dsimp only [densityBarrierDenominator]
    linarith
  exact ⟨by have h:= (div_lt_one hden).mpr hlt; linarith,
    by have h:=div_pos hlog2 hden; linarith⟩

#print axioms densityBarrierDenominator_pos
#print axioms densityBarrier_le_one
#print axioms densityBarrier_inner_lower
#print axioms densityBarrier_far_nonpos
#print axioms densityBarrier_harmonic
#print axioms densityBarrier_contraction_mem_Ioo

end Cantor.InverseSpectral.Realization.Boundary
