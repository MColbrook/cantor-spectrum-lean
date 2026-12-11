module

public import Cantor.InverseSpectral.HomogeneousPW.LogPotentialBounds

/-! # Explicit nonnegative logarithmic majorants for local Green estimates

The majorant is nonnegative everywhere away from its logarithmic pole,
and its actual value on the half-gap circle has a bound depending only
on the allocated boundary density. These are inequalities for literal
integrals, without a Green or capacity assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti Metric Bornology Filter
open scoped Topology ENNReal

def logGreenMajorant (A : Set ℝ) (c d : ℝ) (z : ℂ) : ℝ :=
  1+Real.log (8*d/volume.real A)+boundaryLogPotential A z-Real.log ‖z-(c:ℂ)‖

theorem mass_le_four_radius {A : Set ℝ} {c d : ℝ} (hd : 0<d)
    (hsub : A⊆Icc (c-2*d) (c+2*d)) : volume.real A≤4*d := by
  have h := measureReal_mono (μ:=volume) hsub measure_Icc_lt_top.ne
  have hvol : volume.real (Icc (c-2*d) (c+2*d))=4*d := by
    rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  simpa only [hvol] using h

theorem norm_boundary_sub_center_le {c d x : ℝ} (hx : x∈Icc (c-2*d) (c+2*d)) :
    ‖(x:ℂ)-(c:ℂ)‖≤2*d := by
  rw [←ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem logGreenMajorant_nonneg {A : Set ℝ} (hA : MeasurableSet A) {c d : ℝ} (hd : 0<d)
    (hsub : A⊆Icc (c-2*d) (c+2*d)) (hm : 0<volume.real A) {z : ℂ} (hz : z≠(c:ℂ)) :
    0≤logGreenMajorant A c d z := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-2*d) (c+2*d))).isBounded.subset hsub
  have hn : 0<‖z-(c:ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hmle := mass_le_four_radius hd hsub
  by_cases hfar : 4*d≤‖z-(c:ℂ)‖
  · have hL := log_lower_le_boundaryLogPotential hA hb hm (z:=z) (half_pos hn) (fun x hx=>by
      have hxt := norm_boundary_sub_center_le (hsub hx)
      have htri : ‖z-(c:ℂ)‖≤‖z-(x:ℂ)‖+‖(x:ℂ)-(c:ℂ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z-(x:ℂ)) ((x:ℂ)-(c:ℂ))
      linarith)
    have hratio : 2≤8*d/volume.real A := (le_div_iff₀ hm).mpr (by linarith)
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hratio
    rw [Real.log_div hn.ne' (by norm_num)] at hL
    dsimp [logGreenMajorant]
    linarith
  · have hL := boundaryLogPotential_lower hA hb hm z
    have hlog : Real.log ‖z-(c:ℂ)‖≤Real.log (4*d) :=
      Real.log_le_log hn (le_of_not_ge hfar)
    have hident : Real.log (8*d/volume.real A)+Real.log (volume.real A/2)=Real.log (4*d) := by
      rw [←Real.log_mul (by positivity : 8*d/volume.real A≠0) (by positivity : volume.real A/2≠0)]
      congr 1
      field_simp
      ring
    dsimp [logGreenMajorant]
    linarith

theorem logGreenMajorant_circle_le {A : Set ℝ} (hA : MeasurableSet A) {c d : ℝ} (hd : 0<d)
    (hsub : A⊆Icc (c-2*d) (c+2*d)) (hm : 0<volume.real A) {z : ℂ}
    (hz : ‖z-(c:ℂ)‖=d/2) : logGreenMajorant A c d z≤1+Real.log (40*d/volume.real A) := by
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-2*d) (c+2*d))).isBounded.subset hsub
  have hL := boundaryLogPotential_le_log_of_distance_le hA hb hm (by positivity : 0<5*d/2)
    (z:=z) (fun x hx=>by
      have hxt := norm_boundary_sub_center_le (hsub hx)
      have htri : ‖z-(x:ℂ)‖≤‖z-(c:ℂ)‖+‖(x:ℂ)-(c:ℂ)‖ := by
        simpa only [sub_add_sub_cancel,norm_sub_rev (x:ℂ) (c:ℂ)] using
          norm_add_le (z-(c:ℂ)) ((c:ℂ)-(x:ℂ))
      linarith)
  have hident : Real.log (8*d/volume.real A)+Real.log (5*d/2)-Real.log (d/2)=
      Real.log (40*d/volume.real A) := by
    rw [←Real.log_mul (by positivity : 8*d/volume.real A≠0) (by positivity : 5*d/2≠0),
      ←Real.log_div (by positivity : (8*d/volume.real A)*(5*d/2)≠0) (by positivity : d/2≠0)]
    congr 1
    field_simp
    ring
  dsimp [logGreenMajorant]
  rw [hz]
  linarith

theorem logGreenMajorant_circle_le_density {A : Set ℝ} (hA : MeasurableSet A) {c d kappa : ℝ}
    (hd : 0<d) (hkappa : 0<kappa) (hsub : A⊆Icc (c-2*d) (c+2*d))
    (hmass : kappa*d/2≤volume.real A) {z : ℂ} (hz : ‖z-(c:ℂ)‖=d/2) :
    logGreenMajorant A c d z≤1+Real.log (80/kappa) := by
  have hm : 0<volume.real A := (by positivity : 0<kappa*d/2).trans_le hmass
  have hratio : 40*d/volume.real A≤80/kappa :=
    (div_le_div_iff₀ hm hkappa).mpr (by nlinarith)
  have hlog := Real.log_le_log (by positivity : 0<40*d/volume.real A) hratio
  have hval := logGreenMajorant_circle_le hA hd hsub hm hz
  linarith

#print axioms logGreenMajorant_nonneg
#print axioms logGreenMajorant_circle_le
#print axioms logGreenMajorant_circle_le_density

end Cantor.InverseSpectral.HomogeneousPW
