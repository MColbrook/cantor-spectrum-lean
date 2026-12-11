module

public import Cantor.InverseSpectral.InfiniteAbel.ActualEvaluationGluing
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationNonrealMajorant
public import Cantor.InverseSpectral.InfiniteAbel.IsolatedRemoval
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Infinity

/-! # Constructed actual equal-character evaluation differential

The genuine equal-character slit gluing constructs the function away
from the actual nodes. Its proved whole-domain harmonic bound makes
each node removable, using the proved actual local discreteness.
The resulting single-valued function is holomorphic on the entire
compact Denjoy domain, has an actual global power harmonic majorant,
and satisfies the full planar normalization zF(z)→0. Its exact source
formula is preserved on the complete source domain, including the
exterior real axis. Boundary L1 membership and the evaluation identity
remain separate steps; no reproducing-kernel identity is assumed here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_equal_character_evaluation_differential
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi) :
    ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F (realCarrier (compactSpectrum E))ᶜ ∧
      EqOn F (d.evaluationSource hE hmin hU theta psi nu) evaluationSourceDomain ∧
      HasPowerHarmonicMajorant (compactSpectrum E) F ∧
      Tendsto (fun w : ℂ=>w*F w) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨f,hf,heqSource⟩ := d.exists_actual_evaluation_gluing_off_nodes hE hmin hU hmu hgap theta psi nu hs heq
  obtain ⟨gamma,hgamma,H,hH,hH0,hBound⟩ :=
    d.exists_actual_evaluation_nonreal_majorant hE hmin hU hgap hmu theta psi nu hs hprod
  have ho : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  have hnonreal : ∀w∈(realCarrier (compactSpectrum E))ᶜ,w.im≠0 → ‖f w‖^gamma≤H w := by
    intro w hw hwi
    have hsrc : w∈evaluationSourceDomain :=
      ⟨fun h=>hwi (by rw [h,zero_im]),kelvinCoordinate_not_mem_ray_of_im_ne_zero hwi⟩
    rw [heqSource hsrc]
    exact hBound w hwi
  obtain ⟨F,hF,hFf,hFB⟩ := exists_analytic_extension_of_codiscrete_nonreal_rpow_bound ho
    (d.evaluationNodes_compl_mem_codiscreteWithin hE hmin hU theta psi)
    (d.evaluationNodes_subset_real theta psi) hf hgamma
    (fun z hz=>(hH z hz).1.continuousAt.continuousWithinAt) hnonreal
  have hsource : EqOn F (d.evaluationSource hE hmin hU theta psi nu) evaluationSourceDomain := by
    intro w hw
    exact (hFf (d.evaluationSourceDomain_subset_nodeDomain hmin theta psi hw)).trans (heqSource hw)
  exact ⟨F,hF,hsource,⟨gamma,hgamma,H,hH,hH0,hFB⟩,
    d.tendsto_mul_of_eqOn_evaluationSource hE hmin hU hgap theta psi nu hs hsource⟩

#print axioms exists_actual_equal_character_evaluation_differential

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
