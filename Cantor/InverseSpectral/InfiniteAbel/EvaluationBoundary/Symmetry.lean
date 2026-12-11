module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Actual
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelNormalization
public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.NonzeroTrace

/-! # Literal reflected evaluation traces

Actual Schwarz symmetry fixes the lower trace as the conjugate of the
upper trace. The source constants are genuinely positive real values
at physical minus one; no choice of their phases is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ComplexConjugate

theorem lower_nontangential_trace_of_conjugation {F : ℂ→ℂ} {t : ℝ} {a : ℂ}
    (hsym : ∀z : ℂ,z.im≠0 → F (conj z)=conj (F z))
    (hup : HasUpperNontangentialTrace F t a) :
    HasLowerNontangentialTrace F t (conj a) := by
  intro aperture ha
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hup aperture ha).comp (conj_lowerCone_tendsto_upperCone t aperture))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he := congrArg (conj : ℂ→ℂ) (hsym z hz.1.ne)
  simpa only [Function.comp_def,conj_conj] using he

#print axioms lower_nontangential_trace_of_conjugation

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceCompactBranch_conj_nonreal
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ)
    {z : ℂ} (hz : z.im≠0) :
    d.sourceCompactBranch hE hmin hU theta (conj z)=
      conj (d.sourceCompactBranch hE hmin hU theta z) := by
  have hz0 : z≠0 := by intro he;exact hz (by rw [he,zero_im])
  have ht : (kelvinCoordinate z).im≠0 := by
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) (Complex.normSq_pos.mpr hz0).ne'
  have htc : kelvinCoordinate (conj z)=conj (kelvinCoordinate z) := by
    simp only [kelvinCoordinate,map_sub,map_inv₀,map_one]
  unfold sourceCompactBranch
  rw [htc,d.sourceKernelBranch_conj hE hmin hU hgap theta (fun h => ht h.1)]

theorem evaluationSource_conj_nonreal
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nu : Measure ℝ) [IsFiniteMeasure nu] {z : ℂ} (hz : z.im≠0) :
    d.evaluationSource hE hmin hU theta psi nu (conj z)=
      conj (d.evaluationSource hE hmin hU theta psi nu z) := by
  have hc (rho : Divisors ℕ) : conj (d.sourceKernelBranch hE hmin hU rho (-1))=
      d.sourceKernelBranch hE hmin hU rho (-1) := by
    apply Complex.ext
    · rfl
    · simp only [conj_im]
      rw [(d.sourceKernelBranch_negative_one_pos hE hmin hU rho).2,neg_zero]
  change (d.sourceCompactBranch hE hmin hU psi (conj z)/
      (d.sourceCompactBranch hE hmin hU theta (conj z)*d.sourceKernelBranch hE hmin hU psi (-1))-
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)*resolventTransform nu (conj z)=_
  rw [d.sourceCompactBranch_conj_nonreal hE hmin hU hgap psi hz,
    d.sourceCompactBranch_conj_nonreal hE hmin hU hgap theta hz,nu.resolventTransform_conj]
  simp only [evaluationSource,sourceCompactBranch,map_mul,map_sub,map_div₀,map_inv₀,hc]

#print axioms sourceCompactBranch_conj_nonreal
#print axioms evaluationSource_conj_nonreal

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
