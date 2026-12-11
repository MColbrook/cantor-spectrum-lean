module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Genuine closure of the power-majorant class under differences

The exponent is reduced to the minimum of the two actual exponents and
one. The canonical subadditivity of positive powers at most one then
gives an explicit harmonic majorant. No function-space membership is
postulated for the difference.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set
open Cantor.InverseSpectral.Realization.Boundary

theorem rpow_le_one_add_rpow_of_exponent_le {x alpha beta : ℝ} (hx : 0≤x)
    (hb : 0<beta) (hba : beta≤alpha) : x^beta≤1+x^alpha := by
  by_cases hx1 : x≤1
  · exact (Real.rpow_le_one hx hx1 hb.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx alpha))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx1)) hba).trans
      (le_add_of_nonneg_left zero_le_one)

theorem HasPowerHarmonicMajorant.sub {K : Set ℝ} {F G : ℂ→ℂ}
    (hF : HasPowerHarmonicMajorant K F) (hG : HasPowerHarmonicMajorant K G) :
    HasPowerHarmonicMajorant K (fun z => F z-G z) := by
  obtain ⟨alpha,ha,U,hU,hU0,hUF⟩ := hF
  obtain ⟨beta,hb,V,hV,hV0,hVG⟩ := hG
  let gamma : ℝ := min (min alpha beta) 1
  have hg : 0<gamma := lt_min (lt_min ha hb) zero_lt_one
  have hga : gamma≤alpha := (min_le_left _ _).trans (min_le_left _ _)
  have hgb : gamma≤beta := (min_le_left _ _).trans (min_le_right _ _)
  have hg1 : gamma≤1 := min_le_right _ _
  let W : ℂ→ℝ := fun z => (1+U z)+(1+V z)
  have hW : HarmonicOnNhd W (realCarrier K)ᶜ := by
    have ht := ((harmonicOnNhd_const (1:ℝ)).add hU).add
      ((harmonicOnNhd_const (1:ℝ)).add hV)
    simpa only [W,Pi.add_apply] using! ht
  refine ⟨gamma,hg,W,hW,?_,?_⟩
  · intro z hz
    exact add_nonneg (by linarith [hU0 z hz]) (by linarith [hV0 z hz])
  · intro z hz
    have h1' := rpow_le_one_add_rpow_of_exponent_le (norm_nonneg (F z)) hg hga
    have h2' := rpow_le_one_add_rpow_of_exponent_le (norm_nonneg (G z)) hg hgb
    have h1 : ‖F z‖^gamma≤1+U z := by linarith [hUF z hz]
    have h2 : ‖G z‖^gamma≤1+V z := by linarith [hVG z hz]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (F z) (G z)) hg.le).trans
      ((Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hg.le hg1).trans
        (add_le_add h1 h2))

#print axioms rpow_le_one_add_rpow_of_exponent_le
#print axioms HasPowerHarmonicMajorant.sub

end Cantor.InverseSpectral.DirectCauchy
