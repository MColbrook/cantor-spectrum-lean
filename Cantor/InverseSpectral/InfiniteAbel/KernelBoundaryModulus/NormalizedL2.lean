module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.L2Mass

/-! # The norm of the actual L2 class with boundary square mass one -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem norm_toLp_eq_one_of_integral_norm_sq {mu : Measure ℝ} {f : ℝ→ℂ}
    (hf : MemLp f 2 mu) (hmass : (∫t,‖f t‖^2∂mu)=1) : ‖hf.toLp f‖=1 := by
  have hinner : inner ℂ (hf.toLp f) (hf.toLp f)=(1 : ℂ) := by
    rw [L2.inner_def]
    calc
      _=∫t,((‖f t‖^2 : ℝ) : ℂ)∂mu := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with t ht
        rw [ht,inner_self_eq_norm_sq_to_K]
        norm_cast
      _=Complex.ofReal (∫t,‖f t‖^2∂mu) := by
        convert! (integral_ofReal (𝕜 := ℂ) (μ := mu) (f := fun t=>‖f t‖^2)) using 1
      _=(1 : ℂ) := congrArg Complex.ofReal hmass
  have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) (hf.toLp f)
  rw [hinner] at hsq
  change ‖hf.toLp f‖^2=1 at hsq
  nlinarith [norm_nonneg (hf.toLp f)]

#print axioms norm_toLp_eq_one_of_integral_norm_sq

end Cantor.InverseSpectral.InfiniteAbel
