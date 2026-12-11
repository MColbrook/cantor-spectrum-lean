module

public import Cantor.InverseSpectral.InfiniteAbel.NodeLogBounds
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The source's actual rational divisor ratio, normalized at -1

The logarithm uses log(x-z), which is analytic on the plane cut along
the nonnegative ray for each nonnegative node. Its explicit constant
makes the actual ratio equal one at -1, exactly as required after the
compactification w=(z+1)⁻¹. Compact norm bounds are proportional to node
distance, allowing summable physical gap widths to control products.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set Metric
open Cantor.Operators
open scoped Topology

def normalizedNodeLog (x c : ℝ) (z : ℂ) : ℂ :=
  Complex.log ((x : ℂ)-z)-Complex.log ((c : ℂ)-z)-
    (Complex.log ((x : ℂ)+1)-Complex.log ((c : ℂ)+1))

theorem analyticOnNhd_normalizedNodeLog {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    AnalyticOnNhd ℂ (normalizedNodeLog x c) (realRay 0)ᶜ := by
  intro z hz
  exact (((analyticAt_const.sub analyticAt_id).clog (node_sub_mem_slitPlane hz hx)).sub
    ((analyticAt_const.sub analyticAt_id).clog (node_sub_mem_slitPlane hz hc))).sub analyticAt_const

theorem normalizedNodeLog_negative_one (x c : ℝ) : normalizedNodeLog x c (-1) = 0 := by
  simp only [normalizedNodeLog, sub_neg_eq_add, sub_self]

theorem exp_normalizedNodeLog {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) {z : ℂ}
    (hz : z ∉ realRay 0) :
    Complex.exp (normalizedNodeLog x c z) =
      (((x : ℂ)-z)/((c : ℂ)-z))*(((c : ℂ)+1)/((x : ℂ)+1)) := by
  have hx1 : (x : ℂ)+1 ≠ 0 := by
    have h : (0 : ℝ)<x+1 := by linarith
    exact_mod_cast h.ne'
  have hc1 : (c : ℂ)+1 ≠ 0 := by
    have h : (0 : ℝ)<c+1 := by linarith
    exact_mod_cast h.ne'
  rw [normalizedNodeLog, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
    Complex.exp_log (Complex.slitPlane_ne_zero (node_sub_mem_slitPlane hz hx)),
    Complex.exp_log (Complex.slitPlane_ne_zero (node_sub_mem_slitPlane hz hc)),
    Complex.exp_log hx1, Complex.exp_log hc1, div_div]
  field_simp [hx1, hc1, Complex.slitPlane_ne_zero (node_sub_mem_slitPlane hz hc)]

theorem exists_compact_normalizedNodeLog_bound {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → ∀ z ∈ K,
      ‖normalizedNodeLog x c z‖ ≤ C*|x-c| := by
  obtain ⟨C, hC, hb⟩ := exists_compact_node_log_bound hK hsub
  refine ⟨C+1, by linarith, fun x c hx hc z hz => ?_⟩
  calc
    _ ≤ ‖Complex.log ((x : ℂ)-z)-Complex.log ((c : ℂ)-z)‖+
      ‖Complex.log ((x : ℂ)+1)-Complex.log ((c : ℂ)+1)‖ := norm_sub_le _ _
    _ ≤ C*|x-c|+|x-c| := add_le_add (hb x c hx hc z hz) (norm_log_node_negative_one_le hx hc)
    _ = _ := by ring

#print axioms analyticOnNhd_normalizedNodeLog
#print axioms normalizedNodeLog_negative_one
#print axioms exp_normalizedNodeLog
#print axioms exists_compact_normalizedNodeLog_bound

end Cantor.InverseSpectral.InfiniteAbel
