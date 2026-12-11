module

public import Cantor.InverseSpectral.Comb.Boundary
public import Cantor.InverseSpectral.Comb.Connected
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Actual boundary paths near the real axis

Each removed slit is attached to the real boundary. Lowering a point along
its vertical segment stays on the boundary. In a ball centered on the real
axis this segment and the subsequent real segment stay in the same ball.
Consequently all real-boundary points have path-connected ball sections.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric

theorem convex_vertical_segment (z : ℂ) :
    Convex ℝ {w : ℂ | w.re=z.re ∧ 0≤w.im ∧ w.im≤z.im} := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_,?_,?_⟩
  · simp only [Complex.add_re,Complex.smul_re,hu.1,hv.1,smul_eq_mul]
    rw [←add_mul,hab,one_mul]
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hu.2.1) (mul_nonneg hb hv.2.1)
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    calc
      a*u.im+b*v.im≤a*z.im+b*z.im := add_le_add
        (mul_le_mul_of_nonneg_left hu.2.2 ha) (mul_le_mul_of_nonneg_left hv.2.2 hb)
      _=z.im := by rw [←add_mul,hab,one_mul]

theorem convex_nonneg_real_axis : Convex ℝ {w : ℂ | 0≤w.re ∧ w.im=0} := by
  intro u hu v hv a b ha hb hab
  constructor
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
  · simp only [Complex.add_im,Complex.smul_im,hu.2,hv.2,smul_eq_mul,mul_zero,add_zero]

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem boundary_subset_closedQuadrant : D.boundary⊆closedQuadrant := by
  rw [←D.frontier_domain,←D.closure_domain]
  exact frontier_subset_closure

theorem mem_boundary_vertical {z w : ℂ} (hz : z∈D.boundary)
    (hre : w.re=z.re) (him : 0≤w.im) (hupper : w.im≤z.im) : w∈D.boundary := by
  rcases hz with (hz | hz) | hz
  · have hw0 : w.im=0 := by linarith [hz.2]
    exact Or.inl (Or.inl ⟨hre.symm ▸ hz.1,hw0⟩)
  · exact Or.inl (Or.inr ⟨hre.trans hz.1,him⟩)
  · obtain ⟨hzi,j,hzre,hzh⟩ := hz
    by_cases hw0 : w.im=0
    · exact Or.inl (Or.inl ⟨hre.symm ▸ hzre.symm ▸ (D.position_pos j).le,hw0⟩)
    · exact Or.inr ⟨lt_of_le_of_ne him (Ne.symm hw0),j,hre.trans hzre,hupper.trans hzh⟩

theorem real_projection_mem_boundary {z : ℂ} (hz : z∈D.boundary) :
    (z.re:ℂ)∈D.boundary :=
  Or.inl (Or.inl ⟨(D.boundary_subset_closedQuadrant hz).1,rfl⟩)

theorem dist_real_projection_le (z : ℂ) (c : ℝ) :
    dist (z.re:ℂ) (c:ℂ)≤dist z (c:ℂ) := by
  calc
    dist (z.re:ℂ) (c:ℂ)=|z.re-c| := by
      rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _≤dist z (c:ℂ) := by
      simpa only [dist_eq_norm,Complex.sub_re,Complex.ofReal_re] using!
        Complex.abs_re_le_norm (z-(c:ℂ))

theorem joinedIn_boundary_ball_real_center {c : ℝ} (hc : 0≤c) {r : ℝ} (hr : 0<r)
    {z : ℂ} (hz : z∈D.boundary ∩ ball (c:ℂ) r) :
    JoinedIn (D.boundary ∩ ball (c:ℂ) r) z (c:ℂ) := by
  have hzq := D.boundary_subset_closedQuadrant hz.1
  have hp : (z.re:ℂ)∈ball (c:ℂ) r :=
    (dist_real_projection_le z c).trans_lt hz.2
  have hproj : JoinedIn (D.boundary ∩ ball (c:ℂ) r) z (z.re:ℂ) := by
    apply JoinedIn.of_segment_subset
    intro w hw
    have hv := (convex_vertical_segment z).segment_subset
      (show z∈{w : ℂ | w.re=z.re ∧ 0≤w.im ∧ w.im≤z.im} from ⟨rfl,hzq.2,le_rfl⟩)
      (show (z.re:ℂ)∈{w : ℂ | w.re=z.re ∧ 0≤w.im ∧ w.im≤z.im} from
        ⟨rfl,le_rfl,hzq.2⟩) hw
    exact ⟨D.mem_boundary_vertical hz.1 hv.1 hv.2.1 hv.2.2,
      (convex_ball (c:ℂ) r).segment_subset hz.2 hp hw⟩
  have hreal : JoinedIn (D.boundary ∩ ball (c:ℂ) r) (z.re:ℂ) (c:ℂ) := by
    apply JoinedIn.of_segment_subset
    intro w hw
    have hv := convex_nonneg_real_axis.segment_subset
      (show (z.re:ℂ)∈{w : ℂ | 0≤w.re ∧ w.im=0} from ⟨hzq.1,rfl⟩)
      (show (c:ℂ)∈{w : ℂ | 0≤w.re ∧ w.im=0} from ⟨hc,rfl⟩) hw
    exact ⟨Or.inl (Or.inl hv),(convex_ball (c:ℂ) r).segment_subset hp (mem_ball_self hr) hw⟩
  exact hproj.trans hreal

theorem isPathConnected_boundary_ball_real_center {c : ℝ} (hc : 0≤c)
    {r : ℝ} (hr : 0<r) : IsPathConnected (D.boundary ∩ ball (c:ℂ) r) := by
  refine ⟨(c:ℂ),⟨Or.inl (Or.inl ⟨hc,rfl⟩),mem_ball_self hr⟩,?_⟩
  intro z hz
  exact (D.joinedIn_boundary_ball_real_center hc hr hz).symm

#print axioms mem_boundary_vertical
#print axioms dist_real_projection_le
#print axioms joinedIn_boundary_ball_real_center
#print axioms isPathConnected_boundary_ball_real_center

end Data

end Cantor.InverseSpectral.Comb
