module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import all Mathlib.Basic.Complex.Basic

/-! # A genuine derivative on the real boundary from an interior derivative limit

Subtracting the proposed affine part gives an arbitrarily small Lipschitz
constant on a convex upper half-disc. Continuity extends that exact estimate
to the diameter. The resulting little-o estimate proves the real derivative.
No analytic continuation or boundary differentiability is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Asymptotics Complex Filter Metric Set UpperHalfPlane
open scoped Topology

theorem hasDerivAt_real_boundary_of_tendsto_derivative
    {F f : ℂ→ℂ} (hF : ContinuousOn F {z : ℂ|0≤z.im})
    (hder : ∀z∈upperHalfPlaneSet,HasDerivAt F (f z) z)
    {x : ℝ} {L : ℂ} (hlim : Tendsto f (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 L)) :
    HasDerivAt (fun t : ℝ=>F (t:ℂ)) L x := by
  rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
  intro epsilon hepsilon
  have hev : ∀ᶠz : ℂ in 𝓝[upperHalfPlaneSet] (x:ℂ),‖f z-L‖≤epsilon := by
    have hzero : Tendsto (fun z : ℂ=>‖f z-L‖) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (hlim.sub_const L).norm
    have h := hzero.eventually (gt_mem_nhds hepsilon)
    exact h.mono (fun z hz=>hz.le)
  obtain ⟨r,hr,hbound⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let S : Set ℂ := ball (x:ℂ) r∩upperHalfPlaneSet
  let G : ℂ→ℂ := fun z=>F z-L*z
  let K : NNReal := ⟨epsilon,hepsilon.le⟩
  have hconv : Convex ℝ S := (convex_ball (x:ℂ) r).inter (convex_halfSpace_im_gt 0)
  have hgder : ∀z∈S,HasDerivWithinAt G (f z-L) S z := by
    intro z hz
    simpa only [G,mul_one,id_eq] using!
      ((hder z hz.2).sub ((hasDerivAt_id z).const_mul L)).hasDerivWithinAt (s:=S)
  have hlip : LipschitzOnWith K G S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [dist_eq_norm,dist_eq_norm]
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hgder
      (fun z hz=>hbound hz) hw hz
  have hsub : closure S⊆{z : ℂ|0≤z.im} := by
    intro z hz
    have h := closure_mono (show S⊆upperHalfPlaneSet from inter_subset_right) hz
    simpa only [Complex.closure_setOfPred_lt_im] using h
  have hgcont : ContinuousOn G (closure S) :=
    (hF.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
  have hlipcl := LipschitzOnWith.closure hgcont hlip
  have hreal (t : ℝ) (ht : t∈ball x r) : (t:ℂ)∈closure S := by
    apply isOpen_ball.inter_closure
    constructor
    · rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real]
      simpa only [Metric.mem_ball,dist_eq_norm] using ht
    · rw [Complex.closure_setOfPred_lt_im]
      simp
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  have hle := hlipcl.dist_le_mul (t:ℂ) (hreal t ht) (x:ℂ) (hreal x (mem_ball_self hr))
  rw [dist_eq_norm,dist_eq_norm,show (K:ℝ)=epsilon from rfl] at hle
  change ‖F (t:ℂ)-F (x:ℂ)-(t-x) • L‖≤epsilon*‖t-x‖
  have heq : F (t:ℂ)-F (x:ℂ)-(t-x) • L=G (t:ℂ)-G (x:ℂ) := by
    dsimp [G]
    push_cast
    ring
  rw [heq]
  simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using! hle

#print axioms hasDerivAt_real_boundary_of_tendsto_derivative

end Cantor.InverseSpectral
