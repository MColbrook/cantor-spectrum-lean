module

public import Cantor.InverseSpectral.Comb.BoundaryLocalConnected
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-! # The actual connected ends of the comb boundary

Beyond the total slit height, the upper boundary tail is precisely the
imaginary-axis ray. The right boundary tail is path connected through its
real-axis backbone. The complement of their union is genuinely compact.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology
open scoped Topology BigOperators OnePoint

theorem convex_right_real_ray (R : ℝ) : Convex ℝ {w : ℂ | R<w.re ∧ w.im=0} := by
  intro u hu v hv a b ha hb hab
  constructor
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    by_cases hb0 : b=0
    · subst b
      have ha1 : a=1 := by simpa using hab
      simpa only [ha1,one_mul,zero_mul,add_zero] using hu.1
    · have hbp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hRsum : a*R+b*R=R := by rw [←add_mul,hab,one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.1.le),mul_pos hbp (sub_pos.mpr hv.1)]
  · simp only [Complex.add_im,Complex.smul_im,hu.2,hv.2,smul_eq_mul,mul_zero,add_zero]

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

def rightBoundaryTail (R : ℝ) : Set ℂ := D.boundary∩{z | R<z.re}
def upperBoundaryTail (R : ℝ) : Set ℂ := D.boundary∩{z | R<z.im}
def boundaryTail (R : ℝ) : Set D.boundary := {z | R<z.val.re ∨ R<z.val.im}

theorem isPathConnected_rightBoundaryTail {R : ℝ} (hR : 0≤R) :
    IsPathConnected (D.rightBoundaryTail R) := by
  let c : ℂ := (R+1:ℝ)
  have hc : c∈D.rightBoundaryTail R :=
    ⟨Or.inl (Or.inl ⟨by change 0≤R+1;linarith,rfl⟩),by change R<R+1;linarith⟩
  refine ⟨c,hc,?_⟩
  intro z hz
  have hzq := D.boundary_subset_closedQuadrant hz.1
  have hp : (z.re:ℂ)∈D.rightBoundaryTail R := ⟨D.real_projection_mem_boundary hz.1,hz.2⟩
  have hv : JoinedIn (D.rightBoundaryTail R) z (z.re:ℂ) := by
    apply JoinedIn.of_segment_subset
    intro w hw
    have hwv := (convex_vertical_segment z).segment_subset
      (show z∈{w : ℂ | w.re=z.re ∧ 0≤w.im ∧ w.im≤z.im} from ⟨rfl,hzq.2,le_rfl⟩)
      (show (z.re:ℂ)∈{w : ℂ | w.re=z.re ∧ 0≤w.im ∧ w.im≤z.im} from
        ⟨rfl,le_rfl,hzq.2⟩) hw
    exact ⟨D.mem_boundary_vertical hz.1 hwv.1 hwv.2.1 hwv.2.2,by change R<w.re;rw [hwv.1];exact hz.2⟩
  have hr : JoinedIn (D.rightBoundaryTail R) (z.re:ℂ) c := by
    apply JoinedIn.of_segment_subset
    intro w hw
    have hwr := (convex_right_real_ray R).segment_subset
      (show (z.re:ℂ)∈{w : ℂ | R<w.re ∧ w.im=0} from ⟨hz.2,rfl⟩)
      (show c∈{w : ℂ | R<w.re ∧ w.im=0} from ⟨by change R<R+1;linarith,rfl⟩) hw
    exact ⟨Or.inl (Or.inl ⟨hR.trans hwr.1.le,hwr.2⟩),hwr.1⟩
  exact (hv.trans hr).symm

theorem upperBoundaryTail_eq_ray {R : ℝ} (hR : (∑'j,D.height j)<R) :
    D.upperBoundaryTail R={z : ℂ | z.re=0 ∧ R<z.im} := by
  have hR0 : 0<R := D.total_height_nonneg.trans_lt hR
  ext z
  constructor
  · intro hz
    change z∈D.boundary ∧ R<z.im at hz
    refine ⟨?_,hz.2⟩
    rcases hz.1 with (hzr | hzi) | hzs
    · exact False.elim (by linarith [hzr.2,hz.2])
    · exact hzi.1
    · obtain ⟨hzi,j,hre,hh⟩ := hzs
      exact False.elim (by linarith [D.height_le_total j,hR,hz.2])
  · intro hz
    exact ⟨Or.inl (Or.inr ⟨hz.1,hR0.le.trans hz.2.le⟩),hz.2⟩

theorem isPathConnected_upperBoundaryTail {R : ℝ} (hR : (∑'j,D.height j)<R) :
    IsPathConnected (D.upperBoundaryTail R) := by
  rw [D.upperBoundaryTail_eq_ray hR]
  have hI : IsPathConnected (Ioi R) := (convex_Ioi R).isPathConnected ⟨R+1,by change R<R+1;linarith⟩
  have himage := hI.image (f:=fun y : ℝ=>(y:ℂ)*I) (by fun_prop)
  have he : (fun y : ℝ=>(y:ℂ)*I) '' Ioi R={z : ℂ | z.re=0 ∧ R<z.im} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using (show (0:ℝ)=0 ∧ R<y from ⟨rfl,hy⟩)
    · intro hz
      refine ⟨z.im,hz.2,?_⟩
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hz.1]
  rwa [he] at himage

theorem not_isBounded_rightBoundaryTail (R : ℝ) : ¬IsBounded (D.rightBoundaryTail R) := by
  intro hb
  obtain ⟨r,hr⟩ := hb.subset_ball (0:ℂ)
  let t := max (max R r) 0+1
  have ht0 : 0<t := by dsimp [t];linarith [le_max_right (max R r) 0]
  have htR : R<t := by dsimp [t];linarith [(le_max_left R r).trans (le_max_left (max R r) 0)]
  have htr : r<t := by dsimp [t];linarith [(le_max_right R r).trans (le_max_left (max R r) 0)]
  have hmem : (t:ℂ)∈D.rightBoundaryTail R := ⟨Or.inl (Or.inl ⟨ht0.le,rfl⟩),htR⟩
  have h := hr hmem
  have hlt : t<r := by
    simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] using h
  exact htr.not_gt hlt

theorem not_isBounded_upperBoundaryTail {R : ℝ} (hR : (∑'j,D.height j)<R) :
    ¬IsBounded (D.upperBoundaryTail R) := by
  rw [D.upperBoundaryTail_eq_ray hR]
  intro hb
  obtain ⟨r,hr⟩ := hb.subset_ball (0:ℂ)
  let t := max (max R r) 0+1
  have ht0 : 0<t := by dsimp [t];linarith [le_max_right (max R r) 0]
  have htR : R<t := by dsimp [t];linarith [(le_max_left R r).trans (le_max_left (max R r) 0)]
  have htr : r<t := by dsimp [t];linarith [(le_max_right R r).trans (le_max_left (max R r) 0)]
  have hmem : ((t:ℂ)*I)∈{z : ℂ | z.re=0 ∧ R<z.im} := by
    simpa using (show (0:ℝ)=0 ∧ R<t from ⟨rfl,htR⟩)
  have h := hr hmem
  have hn : ‖(t:ℂ)*I‖=t := by simp [norm_mul,abs_of_pos ht0]
  have hlt : t<r := by simpa only [mem_ball,dist_zero_right,hn] using h
  exact htr.not_gt hlt

theorem isCompact_boundaryTail_compl {R : ℝ} (hR : 0≤R) : IsCompact (D.boundaryTail R)ᶜ := by
  have hclosed : IsClosed (D.boundary∩{z : ℂ | z.re≤R ∧ z.im≤R}) := by
    rw [←D.frontier_domain]
    exact isClosed_frontier.inter ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const))
  have hb : IsBounded (D.boundary∩{z : ℂ | z.re≤R ∧ z.im≤R}) := by
    have hcb : IsBounded (closedBall (0:ℂ) (2*R)) := isBounded_closedBall
    apply hcb.subset
    intro z hz
    have hzq := D.boundary_subset_closedQuadrant hz.1
    apply mem_closedBall_zero_iff.mpr
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
      rw [abs_of_nonneg hzq.1,abs_of_nonneg hzq.2]
      linarith [hz.2.1,hz.2.2])
  have hc := isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hb⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert hc using 1
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.property,by simpa only [boundaryTail,mem_compl_iff,mem_setOf_eq,not_or,not_lt] using hw⟩
  · rintro ⟨hz,hbounds⟩
    refine ⟨⟨z,hz⟩,?_,rfl⟩
    simpa only [boundaryTail,mem_compl_iff,mem_setOf_eq,not_or,not_lt] using hbounds

#print axioms isPathConnected_rightBoundaryTail
#print axioms isPathConnected_upperBoundaryTail
#print axioms isCompact_boundaryTail_compl

end Data

end Cantor.InverseSpectral.Comb
