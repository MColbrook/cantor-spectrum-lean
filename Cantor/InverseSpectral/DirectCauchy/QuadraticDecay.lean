module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Genuine quadratic decay at infinity

Holomorphy near infinity and zF(z)→0 imply an actual inverse-square norm
bound. The proof removes the singularity of w⁻¹F(w⁻¹) at zero, then uses
its genuine derivative and the canonical first-order big-O theorem.
Thus integrable real-line tails are derived from the manuscript's
normalization rather than appended as an extra Hardy hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Set Asymptotics
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem exists_quadratic_decay_of_holomorphic_at_infinity {F : ℂ→ℂ}
    (hhol : ∀ᶠz : ℂ in cobounded ℂ,DifferentiableAt ℂ F z)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)) :
    ∃C : ℝ,0<C ∧ ∀ᶠz : ℂ in cobounded ℂ,‖F z‖≤C/‖z‖^2 := by
  let K : ℂ→ℂ := fun w => w⁻¹*F (w⁻¹)
  have hK0 : K 0=0 := by simp [K]
  have hKlim : Tendsto K (𝓝[≠] (0:ℂ)) (𝓝 0) := hzero.comp tendsto_inv₀_nhdsNE_zero
  have hKcont : ContinuousAt K 0 := by
    rw [continuousAt_iff_punctured_nhds,hK0]
    exact hKlim
  have hKdiff : ∀ᶠw : ℂ in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ K w := by
    have hev := tendsto_inv₀_nhdsNE_zero.eventually hhol
    filter_upwards [hev,self_mem_nhdsWithin] with w hw hw0
    have hne : w≠0 := hw0
    exact (differentiableAt_inv hne).mul (hw.comp w (differentiableAt_inv hne))
  have hKa := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hKdiff hKcont
  obtain ⟨C,hC⟩ := hKa.differentiableAt.hasDerivAt.isBigO_sub.bound
  let B : ℝ := max C 0+1
  have hB : 0<B := by dsimp only [B];linarith [le_max_right C 0]
  have hKbound : ∀ᶠw : ℂ in 𝓝 (0:ℂ),‖K w‖≤B*‖w‖ := by
    filter_upwards [hC] with w hw
    simp only [hK0,sub_zero] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by dsimp only [B];linarith [le_max_left C 0]) (norm_nonneg w))
  have hb := tendsto_inv₀_cobounded.eventually hKbound
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,(tendsto_norm_cobounded_atTop.eventually_gt_atTop (0:ℝ))] with z hz hzn
  have hz0 : z≠0 := norm_pos_iff.mp hzn
  dsimp only [K] at hz
  rw [inv_inv,norm_mul,norm_inv] at hz
  have hmul := mul_le_mul_of_nonneg_right hz hzn.le
  have hcancel : ‖z‖⁻¹*‖z‖=1 := inv_mul_cancel₀ hzn.ne'
  have hbound : ‖F z‖*‖z‖^2≤B := by nlinarith [hmul,hcancel]
  exact (le_div_iff₀ (sq_pos_of_pos hzn)).mpr hbound

theorem DenjoyHardyDifferential.exists_quadratic_decay {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hF : DenjoyHardyDifferential K F) :
    ∃C : ℝ,0<C ∧ ∀ᶠz : ℂ in cobounded ℂ,‖F z‖≤C/‖z‖^2 := by
  have hcarrier : IsCompact (realCarrier K) := by
    have heq : realCarrier K=Complex.ofReal '' K := by
      ext z
      constructor
      · intro hz
        exact ⟨z.re,hz.2,Complex.ext (by simp) (by simpa using hz.1.symm)⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨by simp,hx⟩
    rw [heq]
    exact hK.image Complex.continuous_ofReal
  apply exists_quadratic_decay_of_holomorphic_at_infinity _ hF.zeroAtInfinity
  obtain ⟨R,hR⟩ := hcarrier.isBounded.exists_norm_le
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z hzR
  have hz : z∈(realCarrier K)ᶜ := fun hzin => not_lt_of_ge (hR z hzin) hzR
  exact (hF.holomorphic z hz).differentiableAt
    ((hcarrier.isClosed.isOpen_compl).mem_nhds hz)

#print axioms exists_quadratic_decay_of_holomorphic_at_infinity
#print axioms DenjoyHardyDifferential.exists_quadratic_decay

end Cantor.InverseSpectral.DirectCauchy
