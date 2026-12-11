module

public import Cantor.Operators.GreenCrossEvaluation
public import Cantor.Operators.PerronGreenSymmetry

/-! # Exact Green evaluation for actual classical zero-boundary sources

The genuine compact Green test identity is first paired with an actual
smooth function harmonic near the pole. Classical H¹₀ reciprocity then
gives the source formula for a smooth zero-boundary function. The source
need not be supported away from the boundary. All coefficients and signs
come from the proved planar logarithmic fundamental solution.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions

theorem regularizedGreen_pairing_harmonic_near_pole {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ)) {p : ℂ} (hp : p ∈ Ω)
    (B : ContDiffBump p) (hB : tsupport (B : ℂ → ℝ) ⊆ Ω)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v Ω)
    (hΔv : ∀z ∈ tsupport (B : ℂ → ℝ), Δ v z = 0) :
    (∫z in Ω, v z * Δ (regularizedGreen Ω p B) z) = -(2*Real.pi)*v p := by
  obtain ⟨f,hf,hfc,hfs,-,hfeq⟩ :=
    hv.exists_contDiff_eventuallyEq_on_isCompact B.hasCompactSupport Ω.isOpen hB
  let φ : 𝓓(Ω,ℝ) := ⟨f,hf,hfc,hfs⟩
  have hφ : ∀z ∈ tsupport (B : ℂ → ℝ), (φ : ℂ → ℝ) =ᶠ[𝓝 z] v := hfeq
  have hΔφ : ∀z ∈ tsupport (B : ℂ → ℝ), Δ (φ : ℂ → ℝ) z = 0 := by
    intro z hz
    rw [(laplacian_congr_nhds (hφ z hz)).self_of_nhds,hΔv z hz]
  have hpB : p ∈ tsupport (B : ℂ → ℝ) := by
    apply subset_tsupport
    change B p ≠ 0
    rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)]
    norm_num
  have hφp : φ p = v p := (hφ p hpB).self_of_nhds
  have hs : (∫z, Δ (φ : ℂ → ℝ) z * regularizedGreen Ω p B z) =
      -(2*Real.pi)*v p := by
    calc
      _ = ∫z, Δ (φ : ℂ → ℝ) z * perronGreen Ω p z := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          dsimp only
          rw [regularizedGreen_eq_green_add,mul_add]
          by_cases hz : z ∈ tsupport (B : ℂ → ℝ)
          · rw [hΔφ z hz,zero_mul,zero_mul,add_zero]
          · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero,add_zero])
      _ = _ := by rw [integral_laplacian_test_mul_perronGreen hb hp φ,hφp]
  have hreg : ContDiffOn ℝ 2 (regularizedGreen Ω p B) Ω :=
    (contDiffOn_regularizedGreen Ω.isOpen hb hp B).of_le (by simp)
  have hibp := hreg.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  simp only [smul_eq_mul] at hibp
  calc
    _ = ∫z in Ω, φ z * Δ (regularizedGreen Ω p B) z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      by_cases hzB : z ∈ tsupport (B : ℂ → ℝ)
      · rw [(hφ z hzB).self_of_nhds]
      · rw [laplacian_regularizedGreen_eq_zero_of_notMem_tsupport Ω.isOpen hb hp hz B hzB,
          mul_zero,mul_zero]
    _ = ∫z, φ z * Δ (regularizedGreen Ω p B) z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp only [φ.zero_on_compl hz,Pi.zero_apply,zero_mul])
    _ = ∫z, Δ (φ : ℂ → ℝ) z * regularizedGreen Ω p B z := hibp.symm
    _ = _ := hs

theorem classical_zero_boundary_green_source {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ ∈ frontier (Ω : Set ℂ), ∃w : ℂ → ℝ, IsBarrier (Ω : Set ℂ) ξ w)
    {p : ℂ} (hp : p ∈ Ω) {v : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (hvc : ContinuousOn v (closure (Ω : Set ℂ)))
    (hv0 : ∀ξ ∈ frontier (Ω : Set ℂ), v ξ = 0)
    (hforce : MemLp (Δ v) 2 (volume.restrict (Ω : Set ℂ)))
    (hnearp : ∀ᶠz in 𝓝 p, Δ v z = 0) :
    (∫z in Ω, perronGreen Ω p z * Δ v z) = -(2*Real.pi)*v p := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ω.isOpen.mem_nhds hp) hnearp)
  let B : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  have hBs : tsupport (B : ℂ → ℝ) ⊆ ball p r := by
    rw [B.tsupport_eq]
    intro z hz
    exact lt_of_le_of_lt (mem_closedBall.mp hz) (by change r/2 < r; linarith)
  have hB : tsupport (B : ℂ → ℝ) ⊆ Ω := fun z hz => (hball (hBs hz)).1
  have hΔB : ∀z ∈ tsupport (B : ℂ → ℝ), Δ v z = 0 :=
    fun z hz => (hball (hBs hz)).2
  have heval := regularizedGreen_pairing_harmonic_near_pole hb hp B hB hv hΔB
  have hrec := setIntegral_mul_laplacian_comm_of_classical_zero_boundary hb hv hvc hv0
    (contDiffOn_regularizedGreen Ω.isOpen hb hp B)
    (continuousOn_regularizedGreen Ω.isOpen hb hreg hp B)
    (regularizedGreen_eq_zero_frontier Ω.isOpen hb hreg hp B hB)
    hforce (memLp_laplacian_regularizedGreen Ω.isOpen hb hp B hB)
  calc
    _ = ∫z in Ω, regularizedGreen Ω p B z * Δ v z := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        dsimp only
        rw [regularizedGreen_eq_green_add,add_mul]
        by_cases hz : z ∈ tsupport (B : ℂ → ℝ)
        · rw [hΔB z hz,mul_zero,mul_zero,add_zero]
        · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul,add_zero])
    _ = ∫z in Ω, v z * Δ (regularizedGreen Ω p B) z := hrec.symm
    _ = _ := heval

#print axioms regularizedGreen_pairing_harmonic_near_pole
#print axioms classical_zero_boundary_green_source

end Cantor.Operators
