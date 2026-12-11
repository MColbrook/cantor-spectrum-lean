module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicWeightSquare

/-! # Every positive power of a genuine harmonic-weight analytic norm

Actual local harmonic conjugation constructs a holomorphic function with
exactly the weighted norm, including its zeros. Canonical positive-power
subharmonicity therefore applies for every positive exponent.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem subharmonicOn_harmonic_weight_norm_rpow {Omega : Set ℂ} (hO : IsOpen Omega)
    {u : ℂ→ℝ} (hu : HarmonicOnNhd u Omega) {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f Omega)
    {beta : ℝ} (hb : 0<beta) :
    SubharmonicOn (fun z=>(‖f z‖*Real.exp (u z))^beta) Omega := by
  apply subharmonicOn_of_locally_subharmonicOn
  intro p hp
  have h2u : HarmonicOnNhd (fun z=>2*u z) Omega := by
    convert! hu.const_smul (c := (2 : ℝ)) using 1
  obtain ⟨r,hr,hsub,F,hF,hEq⟩ := exists_local_norm_square_harmonic_weight hO h2u hf hp
  have hnorm (z : ℂ) (hz : z∈ball p r) : ‖F z‖=‖f z‖*Real.exp (u z) := by
    have hs := hEq z hz
    have he : Real.exp (2*u z)=Real.exp (u z)^2 := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    rw [he,←mul_pow] at hs
    have hn : 0≤‖f z‖*Real.exp (u z) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    nlinarith [norm_nonneg (F z)]
  have hS := holomorphic_norm_rpow_subharmonicOn isOpen_ball hF.differentiableOn hb
  have hE : EqOn (fun z=>(‖f z‖*Real.exp (u z))^beta) (fun z=>‖F z‖^beta) (ball p r) :=
    fun z hz=>by dsimp only [];rw [hnorm z hz]
  exact ⟨ball p r,isOpen_ball,mem_ball_self hr,(hS.congr isOpen_ball hE).mono inter_subset_right⟩

#print axioms subharmonicOn_harmonic_weight_norm_rpow

end Cantor.InverseSpectral.InfiniteAbel
