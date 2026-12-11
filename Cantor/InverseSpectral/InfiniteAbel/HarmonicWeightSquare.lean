module

public import Cantor.InverseSpectral.InfiniteAbel.GreenLogDiscExtension
public import Cantor.InverseSpectral.DirectCauchy.HolomorphicNormPower

/-! # Genuine local analytic squares for harmonic exponential weights

Canonical harmonic conjugation constructs the local analytic function,
including at zeros of the polynomial factor. The independently checked
positive-power subharmonic theorem then yields actual subharmonicity.
No local branch or mean-value inequality is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem exists_local_norm_square_harmonic_weight {Omega : Set ℂ} (hO : IsOpen Omega)
    {u : ℂ→ℝ} (hu : HarmonicOnNhd u Omega) {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f Omega)
    {p : ℂ} (hp : p∈Omega) :
    ∃r : ℝ,0<r ∧ ball p r⊆Omega ∧ ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F (ball p r) ∧
      ∀z∈ball p r,‖F z‖^2=‖f z‖^2*Real.exp (u z) := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hO p hp
  have hh : HarmonicOnNhd (fun z=>u z/2) (ball p r) := by
    convert! (hu.mono hsub).const_smul (c := (1/2 : ℝ)) using 1
    funext z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨L,hL,hRe⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let F : ℂ→ℂ := fun z=>f z*Complex.exp (L z)
  have hF : AnalyticOnNhd ℂ F (ball p r) := (hf.mono hsub).mul hL.cexp
  refine ⟨r,hr,hsub,F,hF,?_⟩
  intro z hz
  have hRe' : (L z).re=u z/2 := hRe hz
  have he : Real.exp (L z).re^2=Real.exp (u z) := by
    rw [pow_two,←Real.exp_add,hRe']
    congr 1
    ring
  change ‖f z*Complex.exp (L z)‖^2=‖f z‖^2*Real.exp (u z)
  rw [norm_mul,mul_pow,Complex.norm_exp,he]

theorem subharmonicOn_of_local_analytic_norm_square {Omega : Set ℂ} {M : ℂ→ℝ}
    (hloc : ∀p∈Omega,∃r : ℝ,0<r ∧ ball p r⊆Omega ∧
      ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F (ball p r) ∧ ∀z∈ball p r,M z=‖F z‖^2) :
    SubharmonicOn M Omega := by
  apply subharmonicOn_of_locally_subharmonicOn
  intro p hp
  obtain ⟨r,hr,hsub,F,hF,hEq⟩ := hloc p hp
  have hS := holomorphic_norm_rpow_subharmonicOn isOpen_ball hF.differentiableOn (by norm_num : (0 : ℝ)<2)
  have hEq' : EqOn M (fun z=>‖F z‖^(2 : ℝ)) (ball p r) := by
    intro z hz
    simpa only [Real.rpow_two] using hEq z hz
  exact ⟨ball p r,isOpen_ball,mem_ball_self hr,(hS.congr isOpen_ball hEq').mono inter_subset_right⟩

theorem subharmonicOn_norm_square_harmonic_weight {Omega : Set ℂ} (hO : IsOpen Omega)
    {u : ℂ→ℝ} (hu : HarmonicOnNhd u Omega) {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f Omega) :
    SubharmonicOn (fun z=>‖f z‖^2*Real.exp (u z)) Omega := by
  apply subharmonicOn_of_local_analytic_norm_square
  intro p hp
  obtain ⟨r,hr,hsub,F,hF,hEq⟩ := exists_local_norm_square_harmonic_weight hO hu hf hp
  exact ⟨r,hr,hsub,F,hF,fun z hz=>(hEq z hz).symm⟩

#print axioms exists_local_norm_square_harmonic_weight
#print axioms subharmonicOn_of_local_analytic_norm_square
#print axioms subharmonicOn_norm_square_harmonic_weight

end Cantor.InverseSpectral.InfiniteAbel
