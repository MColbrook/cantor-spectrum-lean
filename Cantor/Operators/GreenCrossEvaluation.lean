module

public import Cantor.Operators.GreenPoleForcing
public import Cantor.Operators.PerronGreenTestIdentity
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Exact cross evaluation of genuinely regularized Green functions

An actual smooth compact extension agrees with the first Green function
near the second pole cutoff. Green's test identity evaluates the cross
Dirichlet integral, including its sign and the exact factor 2*pi.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions

theorem regularizedGreen_cross_integral {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    {p q : ℂ} (hp : p∈Ω) (hq : q∈Ω)
    (B : ContDiffBump p) (hB : tsupport (B : ℂ→ℝ)⊆Ω)
    (C : ContDiffBump q) (hC : tsupport (C : ℂ→ℝ)⊆Ω)
    (hBC : Disjoint (tsupport (B : ℂ→ℝ)) (tsupport (C : ℂ→ℝ))) :
    (∫z in Ω,regularizedGreen Ω p B z*Δ (regularizedGreen Ω q C) z)=
      -(2*Real.pi)*regularizedGreen Ω p B q := by
  let u := regularizedGreen Ω p B
  let v := regularizedGreen Ω q C
  let U : Set ℂ := (Ω : Set ℂ)\tsupport (B : ℂ→ℝ)
  have hU : IsOpen U := Ω.isOpen.inter (isClosed_tsupport _).isOpen_compl
  have hCU : tsupport (C : ℂ→ℝ)⊆U := by
    intro z hz
    exact ⟨hC hz,fun hzB=>Set.disjoint_left.mp hBC hzB hz⟩
  have huU : ContDiffOn ℝ ∞ u U :=
    (contDiffOn_regularizedGreen Ω.isOpen hb hp B).mono Set.diff_subset
  obtain ⟨f,hf,hfc,hfs,-,hfeq⟩ :=
    huU.exists_contDiff_eventuallyEq_on_isCompact C.hasCompactSupport hU hCU
  let φ : 𝓓(Ω,ℝ) := ⟨f,hf,hfc,hfs.trans Set.diff_subset⟩
  have hφ : ∀z∈tsupport (C : ℂ→ℝ),(φ : ℂ→ℝ)=ᶠ[𝓝 z] u := hfeq
  have hΔφ : ∀z∈tsupport (C : ℂ→ℝ),Δ (φ : ℂ→ℝ) z=0 := by
    intro z hz
    rw [(laplacian_congr_nhds (hφ z hz)).self_of_nhds]
    exact laplacian_regularizedGreen_eq_zero_of_notMem_tsupport Ω.isOpen hb hp (hC hz) B
      (hCU hz).2
  have hqC : q∈tsupport (C : ℂ→ℝ) := by
    apply subset_tsupport
    change C q≠0
    rw [C.one_of_mem_closedBall (mem_closedBall_self C.rIn_pos.le)]
    norm_num
  have hφq : φ q=u q := (hφ q hqC).self_of_nhds
  have hsource : (∫z,Δ (φ : ℂ→ℝ) z*v z)= -(2*Real.pi)*u q := by
    calc
      _ = ∫z,Δ (φ : ℂ→ℝ) z*perronGreen Ω q z := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z=>by
          dsimp only [v]
          rw [regularizedGreen_eq_green_add,mul_add]
          by_cases hz : z∈tsupport (C : ℂ→ℝ)
          · rw [hΔφ z hz,zero_mul,zero_mul,add_zero]
          · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero,add_zero])
      _ = _ := by rw [integral_laplacian_test_mul_perronGreen hb hq φ,hφq]
  have hv : ContDiffOn ℝ 2 v Ω :=
    (contDiffOn_regularizedGreen Ω.isOpen hb hq C).of_le (by simp)
  have hibp := hv.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  simp only [smul_eq_mul] at hibp
  calc
    _ = ∫z in Ω,φ z*Δ v z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      by_cases hzC : z∈tsupport (C : ℂ→ℝ)
      · rw [(hφ z hzC).self_of_nhds]
      · have hzv : Δ v z=0 :=
          laplacian_regularizedGreen_eq_zero_of_notMem_tsupport Ω.isOpen hb hq hz C hzC
        rw [hzv,mul_zero,mul_zero]
    _ = ∫z,φ z*Δ v z := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz=>by simp only [φ.zero_on_compl hz,Pi.zero_apply,zero_mul])
    _ = ∫z,Δ (φ : ℂ→ℝ) z*v z := hibp.symm
    _ = _ := hsource

#print axioms regularizedGreen_cross_integral

end Cantor.Operators
