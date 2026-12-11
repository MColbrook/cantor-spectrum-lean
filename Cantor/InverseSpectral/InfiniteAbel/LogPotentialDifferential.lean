module

public import Cantor.InverseSpectral.InfiniteAbel.LogPotentialHarmonic
public import Cantor.InverseSpectral.InfiniteAbel.LogKernelDifferential
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-! # The actual logarithmic potential has the actual Cauchy differential

Canonical differentiation under a compact parameter integral supplies
the genuine real Frechet derivative. A fixed continuous real-linear
functional extracts its complex Green differential and commutes with
the Bochner integral. The checked local logarithm kernel then gives the
literal inverse Cauchy integral, including its sign.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def greenDifferentialFunctional : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  -(ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)))+
    I • (ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ I))

theorem greenDifferentialFunctional_apply (A : ℂ →L[ℝ] ℝ) :
    greenDifferentialFunctional A= -((A 1 : ℝ) : ℂ)+I*((A I : ℝ) : ℂ) := by
  simp [greenDifferentialFunctional]

theorem complexGreenDifferential_eq_functional {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    complexGreenDifferential u z=greenDifferentialFunctional (fderiv ℝ u z) := by
  rw [complexGreenDifferential_eq_neg_partial hu,greenDifferentialFunctional_apply]
  ring

theorem hasFDerivAt_compactLogPotential {K : Set ℝ} (hK : IsCompact K) (mu : Measure K)
    [IsFiniteMeasure mu] {z : ℂ} (hz : z∈(realCarrier K)ᶜ) :
    HasFDerivAt (compactLogPotential K mu)
      (∫t : K,fderiv ℝ (fun w : ℂ=>Real.log ‖w-(t.val : ℂ)‖) z ∂mu) z ∧
      Integrable (fun t : K=>fderiv ℝ (fun w : ℂ=>Real.log ‖w-(t.val : ℂ)‖) z) mu := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℂ × ℂ → ℝ := fun p=>Real.log ‖p.1-p.2‖
  let W : Set (ℂ × ℂ) := {p|p.1≠p.2}
  let embed : K → ℂ := fun t=>(t.val : ℂ)
  have hembed : Continuous embed := Complex.continuous_ofReal.comp continuous_subtype_val
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hF : ContDiffOn ℝ 1 F W := by
    intro p hp
    have hlog : ContDiffAt ℝ 1 (fun w : ℂ=>Real.log ‖w‖) (p.1-p.2) :=
      (analyticAt_id.harmonicAt_log_norm (sub_ne_zero.mpr hp)).1.of_le one_le_two
    exact (hlog.comp p (contDiff_fst.sub contDiff_snd).contDiffAt).contDiffWithinAt
  have hx : ∀t : K,(z,embed t)∈W := by
    intro t heq
    apply hz
    change z=(t.val : ℂ) at heq
    rw [heq]
    exact ⟨by simp,by simpa only [ofReal_re] using t.property⟩
  have hDeriv := hasFDerivAt_integral_smul_of_contDiffOn (μ:=mu) (g:=fun _=>(1 : ℝ))
    (integrable_const 1) hembed hW hF hx
  have hD : ContDiffOn ℝ 0 (fun p : ℂ × ℂ=>fderiv ℝ (fun w=>F (w,p.2)) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m:=0) hF hW
  have hInt := integrable_smul_of_continuousOn (μ:=mu) (g:=fun _=>(1 : ℝ))
    (integrable_const 1) hembed hD.continuousOn hx
  constructor
  · convert! hDeriv using 1 <;> simp only [one_smul,F,embed] <;> rfl
  · simpa only [one_smul,F,embed] using! hInt

theorem complexGreenDifferential_compactLogPotential {K : Set ℝ} (hK : IsCompact K)
    (mu : Measure K) [IsFiniteMeasure mu] {z : ℂ} (hz : z∈(realCarrier K)ᶜ) :
    complexGreenDifferential (compactLogPotential K mu) z=
      ∫t : K,((t.val : ℂ)-z)⁻¹ ∂mu := by
  have hData := hasFDerivAt_compactLogPotential hK mu hz
  rw [complexGreenDifferential_eq_functional hData.1.differentiableAt,hData.1.fderiv,
    ← greenDifferentialFunctional.integral_comp_comm hData.2]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    change greenDifferentialFunctional (fderiv ℝ (fun w : ℂ=>Real.log ‖w-(t.val : ℂ)‖) z)=((t.val : ℂ)-z)⁻¹
    have hzt : z≠(t.val : ℂ) := by
      intro heq
      apply hz
      rw [heq]
      exact ⟨by simp,by simpa only [ofReal_re] using t.property⟩
    have hlog := harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex (a := (t.val : ℂ)) hzt
    rw [← complexGreenDifferential_eq_functional (hlog.1.differentiableAt two_ne_zero)]
    exact complexGreenDifferential_log_norm_sub hzt)

#print axioms greenDifferentialFunctional_apply
#print axioms complexGreenDifferential_eq_functional
#print axioms hasFDerivAt_compactLogPotential
#print axioms complexGreenDifferential_compactLogPotential

end Cantor.InverseSpectral.InfiniteAbel
