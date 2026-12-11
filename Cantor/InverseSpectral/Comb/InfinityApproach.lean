module

public import Cantor.InverseSpectral.Comb.InvertedBoundary
public import Cantor.InverseSpectral.Comb.DomainTails
public import TauCeti.Topology.ClusterSet

/-! # A genuine single approach region at the comb's infinity

The inverse images of the connected rectangular domain tails are
preconnected neighborhoods of zero inside the actual inverted domain.
Explicit inverse-norm bounds show they are cofinal among all small balls.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter TauCeti
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem norm_sub_exterior_pos {z : ℂ} (hz : z∈D.domain) : 0<‖z-exteriorPoint‖ := by
  have hr : 0<(z-exteriorPoint).re := by simp only [exteriorPoint,Complex.sub_re,
    Complex.neg_re,Complex.one_re,Complex.I_re];linarith [hz.1]
  exact hr.trans_le (Complex.re_le_norm _)

theorem image_domainTail_subset_inv_ball {R : ℝ} (hR : 0<R) :
    (fun z : ℂ=>(z-exteriorPoint)⁻¹) '' D.domainTail R⊆ball (0:ℂ) R⁻¹ := by
  rintro w ⟨z,hz,rfl⟩
  have hn : R<‖z-exteriorPoint‖ := by
    change R<‖z-(-1-I)‖
    rcases hz.2 with hre | him
    · have hcomp := Complex.re_le_norm (z-exteriorPoint)
      simp only [exteriorPoint,Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.I_re] at hcomp
      linarith
    · have hcomp := Complex.im_le_norm (z-exteriorPoint)
      simp only [exteriorPoint,Complex.sub_im,Complex.neg_im,Complex.one_im,Complex.I_im] at hcomp
      linarith
  rw [mem_ball,dist_zero_right,norm_inv]
  exact (inv_lt_inv₀ (D.norm_sub_exterior_pos hz.1) hR).mpr hn

theorem inverted_small_ball_subset_domainTail {R : ℝ} (hR : 0≤R) :
    D.invertedDomain∩ball (0:ℂ) (2*(R+1))⁻¹⊆
      (fun z : ℂ=>(z-exteriorPoint)⁻¹) '' D.domainTail R := by
  rintro w ⟨⟨z,hz,rfl⟩,hw⟩
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  by_contra ht
  have hbox : z.re≤R ∧ z.im≤R := by
    change ¬(R<z.re ∨ R<z.im) at ht
    simpa only [not_or,not_lt] using ht
  have hzr : 0≤(z-exteriorPoint).re := by
    simp only [exteriorPoint,Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.I_re]
    linarith [hz.1]
  have hzi : 0≤(z-exteriorPoint).im := by
    simp only [exteriorPoint,Complex.sub_im,Complex.neg_im,Complex.one_im,Complex.I_im]
    linarith [hz.2.1]
  have hn : ‖z-exteriorPoint‖≤2*(R+1) := by
    change ‖z-(-1-I)‖≤2*(R+1)
    have h := Complex.norm_le_abs_re_add_abs_im (z-exteriorPoint)
    rw [abs_of_nonneg hzr,abs_of_nonneg hzi] at h
    simp only [exteriorPoint,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] at h
    linarith [hbox.1,hbox.2]
  have hK : 0<2*(R+1) := by positivity
  have hinv := (inv_le_inv₀ hK (D.norm_sub_exterior_pos hz)).mpr hn
  have hsmall : ‖z-exteriorPoint‖⁻¹<(2*(R+1))⁻¹ := by
    simpa only [mem_ball,dist_zero_right,norm_inv] using hw
  exact not_lt_of_ge hinv hsmall

theorem isPreconnectedApproachAt_inverted_zero : IsPreconnectedApproachAt D.invertedDomain 0 := by
  apply isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
  intro ε hε
  let R := max ((∑'j,D.height j)+1) (2/ε)
  have hRM : (∑'j,D.height j)<R := by dsimp [R];linarith [le_max_left ((∑'j,D.height j)+1) (2/ε)]
  have hR : 0<R := D.total_height_nonneg.trans_lt hRM
  have hRε : R⁻¹<ε := by
    apply (inv_lt_iff_one_lt_mul₀ hR).mpr
    have h2 : (2:ℝ)≤R*ε := (div_le_iff₀ hε).mp (le_max_right ((∑'j,D.height j)+1) (2/ε))
    nlinarith
  let C := (fun z : ℂ=>(z-exteriorPoint)⁻¹) '' D.domainTail R
  have hCsub : C⊆D.invertedDomain∩ball (0:ℂ) ε := by
    intro w hw
    exact ⟨Set.image_mono inter_subset_left hw,
      (ball_subset_ball hRε.le) (D.image_domainTail_subset_inv_ball hR hw)⟩
  have hcont : ContinuousOn (fun z : ℂ=>(z-exteriorPoint)⁻¹) (D.domainTail R) := by
    intro z hz
    have hc : ContinuousAt (fun w : ℂ=>(w-exteriorPoint)⁻¹) z :=
      (continuousAt_id.sub_const exteriorPoint).inv₀ (norm_pos_iff.mp (D.norm_sub_exterior_pos hz.1))
    exact hc.continuousWithinAt
  have hCpre : IsPreconnected C :=
    ((D.isPathConnected_domainTail hRM).image' hcont).isConnected.isPreconnected
  exact ⟨(2*(R+1))⁻¹,inv_pos.mpr (by positivity),C,hCsub,hCpre,
    D.inverted_small_ball_subset_domainTail hR.le⟩

#print axioms image_domainTail_subset_inv_ball
#print axioms inverted_small_ball_subset_domainTail
#print axioms isPreconnectedApproachAt_inverted_zero

end Cantor.InverseSpectral.Comb.Data
