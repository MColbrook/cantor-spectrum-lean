module

public import Cantor.InverseSpectral.DirectCauchy.OuterCutoff

/-! # Constructed cutoff potentials are bounded by actual paired Green functions

The smooth cutoff has an actual regular-domain harmonic extension.
The maximum principle gives its bounds. Its exact source representation
and actual annular L¹ source mass give the universal paired Green bound.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter MeasureTheory TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology Laplacian

theorem paired_localGreen_nonneg {K : Set ℝ} (hK : IsClosed K)
    {p : ℂ} (hp : p ∈ denjoyBallDomain K hK 8) (hpn : ‖p‖ ≤ (1/8 : ℝ)) :
    0 ≤ perronGreen (denjoyBallDomain K hK 8) (2*I) p +
      perronGreen (denjoyBallDomain K hK 8) (-2*I) p := by
  let Ω := denjoyBallDomain K hK 8
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hq (q : ℂ) (hn : ‖q‖=2) (hi : q.im ≠ 0) : 0 ≤ perronGreen Ω q p := by
    have hqΩ : q ∈ Ω := ⟨mem_ball_zero_iff.mpr (by rw [hn]; norm_num),fun h => hi h.1⟩
    apply perronGreen_nonneg_of_mem_closure Ω.isOpen hb hqΩ (subset_closure hp)
    intro heq
    rw [heq,hn] at hpn
    norm_num at hpn
  exact add_nonneg (hq (2*I) (by norm_num [norm_mul]) (by norm_num))
    (hq (-2*I) (by norm_num [norm_mul]) (by norm_num))

theorem exists_uniform_cutoff_potential_green_bound :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∃H : ℂ → ℝ,
        HarmonicOnNhd H (denjoyBallDomain K hK 8) ∧
        ContinuousOn H (closedBall (0 : ℂ) 8) ∧
        EqOn H denjoyOuterCutoff (frontier (denjoyBallDomain K hK 8 : Set ℂ)) ∧
        (∀p ∈ closedBall (0 : ℂ) 8, 0 ≤ H p ∧ H p ≤ 1) ∧
        ∀p ∈ denjoyBallDomain K hK 8, ‖p‖ ≤ (1/8 : ℝ) →
          H p ≤ C*(perronGreen (denjoyBallDomain K hK 8) (2*I) p +
            perronGreen (denjoyBallDomain K hK 8) (-2*I) p) := by
  obtain ⟨C0,hC0,hbound⟩ := exists_uniform_denjoy_green_source_bound
  let M : ℝ := ∫t : ℂ, |Δ denjoyOuterCutoff t|
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  let C : ℝ := C0*M/(2*Real.pi)+1
  have hC00 : 0 ≤ C0 := by linarith
  have hterm : 0 ≤ C0*M/(2*Real.pi) := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro K hK hreg
  let Ω := denjoyBallDomain K hK 8
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hcl : closure (Ω : Set ℂ)=closedBall (0 : ℂ) 8 :=
    closure_denjoyBallDomain K hK (by norm_num)
  obtain ⟨H,hH,hHc,hHb,hformula⟩ := exists_harmonic_extension_green_cutoff_formula
    hb hreg contDiff_denjoyOuterCutoff
  have h0 (p : ℂ) (hp : p ∈ closure (Ω : Set ℂ)) : 0 ≤ H p :=
    (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier Ω.isOpen hb
      continuousOn_const hH hHc (fun ξ hξ => by
        rw [hHb hξ]
        exact (denjoyOuterCutoff_bounds ξ).1) p hp
  have h1 (p : ℂ) (hp : p ∈ closure (Ω : Set ℂ)) : H p ≤ 1 :=
    hH.subharmonicOn.le_of_le_frontier Ω.isOpen hb hHc (harmonicOnNhd_const (1 : ℝ))
      continuousOn_const (fun ξ hξ => by
        rw [hHb hξ]
        exact (denjoyOuterCutoff_bounds ξ).2) p hp
  refine ⟨H,hH,by simpa only [hcl] using hHc,hHb,
    fun p hp => ⟨h0 p (hcl.symm ▸ hp),h1 p (hcl.symm ▸ hp)⟩,?_⟩
  intro p hp hpn
  let P : ℝ := perronGreen Ω (2*I) p+perronGreen Ω (-2*I) p
  have hP : 0 ≤ P := paired_localGreen_nonneg hK hp hpn
  have hinner : ‖p‖ < 1 := by linarith
  have hf := hformula p hp (laplacian_denjoyOuterCutoff_eventually_zero hinner)
  rw [denjoyOuterCutoff_zero_of_norm_le hinner.le,zero_add] at hf
  have hs := hbound K hK hreg p hp hpn (Δ denjoyOuterCutoff)
    integrable_laplacian_denjoyOuterCutoff (fun t ht => laplacian_denjoyOuterCutoff_source ht)
  have hi : (∫t in Ω, perronGreen Ω p t*Δ denjoyOuterCutoff t) ≤ C0*P*M :=
    (Real.le_norm_self _).trans hs
  have hcoef : (0 : ℝ) ≤ 1/(2*Real.pi) := by positivity
  calc
    H p = (1/(2*Real.pi))*(∫t in Ω, perronGreen Ω p t*Δ denjoyOuterCutoff t) := hf
    _ ≤ (1/(2*Real.pi))*(C0*P*M) := mul_le_mul_of_nonneg_left hi hcoef
    _ = (C0*M/(2*Real.pi))*P := by ring
    _ ≤ C*P := by dsimp only [C]; nlinarith

#print axioms paired_localGreen_nonneg
#print axioms exists_uniform_cutoff_potential_green_bound

end Cantor.InverseSpectral.DirectCauchy
