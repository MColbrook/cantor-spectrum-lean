module

public import Cantor.InverseSpectral.DirectCauchy.AnnularUnitIntegral

/-! # Exact cancellation of the annular radius in the proved constant

The actual cover radius is R/(100M), so the coefficient in the proved
integral bound is independent of R. The equality below is proved by
exact field arithmetic; no numerical execution or floating bounds enter.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

def annularIntegralConstant (A kappa B M : ℝ) : ℝ :=
  (100*M+1)*(400*A*B*M/(3*kappa))

theorem annular_integral_coefficient_identity {A kappa B R M : ℝ}
    (hR : 0<R) (hk : 0<kappa) (hM : 0<M) :
    (100*M+1)*(4*A*R*B/(kappa*(3*annularCoverRadius R M)))=
      annularIntegralConstant A kappa B M := by
  dsimp only [annularCoverRadius,annularIntegralConstant]
  field_simp [hR.ne',hk.ne',hM.ne']
  <;> ring

theorem annularIntegralConstant_nonneg {A kappa B M : ℝ}
    (hA : 0≤A) (hk : 0<kappa) (hB : 0≤B) (hM : 0≤M) :
    0≤annularIntegralConstant A kappa B M := by
  dsimp only [annularIntegralConstant]
  positivity

#print axioms annular_integral_coefficient_identity
#print axioms annularIntegralConstant_nonneg

end Cantor.InverseSpectral.DirectCauchy
