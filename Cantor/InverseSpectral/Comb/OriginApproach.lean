module

public import Cantor.InverseSpectral.Comb.DomainTails
public import TauCeti.Topology.ClusterSet

/-! # The genuine unique approach region at the comb's boundary origin

Summability leaves finitely many tall slits, all at positive positions.
Consequently sufficiently narrow rectangles at zero contain only short
slits. Their actual intersections with the domain are path connected.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Filter TauCeti
open scoped Topology BigOperators

theorem convex_complex_box (a b c d : ℝ) :
    Convex ℝ {z : ℂ | z.re∈Ioo a b ∧ z.im∈Ioo c d} := by
  intro u hu v hv α β hα hβ hαβ
  constructor
  · simpa only [Complex.add_re,Complex.smul_re,smul_eq_mul] using!
      (convex_Ioo a b) hu.1 hv.1 hα hβ hαβ
  · simpa only [Complex.add_im,Complex.smul_im,smul_eq_mul] using!
      (convex_Ioo c d) hu.2 hv.2 hα hβ hαβ

namespace Data

variable {J : Type*} (D : Comb.Data J)

def domainBox (A B : ℝ) : Set ℂ := D.domain∩{z | z.re<A ∧ z.im<B}

theorem exists_narrow_no_tall_slit {H : ℝ} (hH : 0<H) :
    ∃A : ℝ,0<A ∧ ∀j,D.position j<A→D.height j<H := by
  let F : Set J := {j | H≤D.height j}
  have hF : F.Finite := D.finite_tall_slits hH
  have hclosed : IsClosed (D.position '' F) := (hF.image D.position).isClosed
  have hzero : (0:ℝ)∉D.position '' F := by
    rintro ⟨j,hj,hj0⟩
    exact (D.position_pos j).ne' hj0
  obtain ⟨A,hA,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 hzero
  refine ⟨A,hA,?_⟩
  intro j hj
  by_contra hn
  have hmem : D.position j∈ball (0:ℝ) A := by
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (D.position_pos j)] using hj
  exact hball hmem ⟨j,le_of_not_gt hn,rfl⟩

theorem top_box_subset_domain {A B : ℝ}
    (hshort : ∀j,D.position j<A→D.height j<B/2) :
    {z : ℂ | z.re∈Ioo 0 A ∧ z.im∈Ioo (B/2) B}⊆D.domainBox A B := by
  intro z hz
  refine ⟨⟨hz.1.1,?_,?_⟩,hz.1.2,hz.2.2⟩
  · have hh : B/2<B := hz.2.1.trans hz.2.2
    linarith [hz.2.1]
  · intro j hj
    exact (hshort j (hj ▸ hz.1.2)).trans hz.2.1

theorem joinedIn_domainBox {A B : ℝ} (hB : 0<B)
    (hshort : ∀j,D.position j<A→D.height j<B/2)
    {z w : ℂ} (hz : z∈D.domainBox A B) (hw : w∈D.domainBox A B) :
    JoinedIn (D.domainBox A B) z w := by
  let Y := (max (max z.im w.im) (B/2)+B)/2
  have hmax : max (max z.im w.im) (B/2)<B := max_lt (max_lt hz.2.2 hw.2.2) (by linarith)
  have hYB : Y<B := by dsimp [Y];linarith
  have hYH : B/2<Y := by dsimp [Y];linarith [le_max_right (max z.im w.im) (B/2)]
  have hzy : z.im≤Y := by dsimp [Y];linarith [(le_max_left z.im w.im).trans (le_max_left (max z.im w.im) (B/2))]
  have hwy : w.im≤Y := by dsimp [Y];linarith [(le_max_right z.im w.im).trans (le_max_left (max z.im w.im) (B/2))]
  let p : ℂ := ⟨z.re,Y⟩
  let q : ℂ := ⟨w.re,Y⟩
  have hv (u v : ℂ) (hu : u∈D.domainBox A B) (hre : v.re=u.re)
      (him : u.im≤v.im) (hiB : v.im<B) : JoinedIn (D.domainBox A B) u v := by
    apply JoinedIn.of_segment_subset
    intro r hr
    have hup := (convex_vertical_up u).segment_subset
      (show u∈{r : ℂ | r.re=u.re ∧ u.im≤r.im} from ⟨rfl,le_rfl⟩)
      (show v∈{r : ℂ | r.re=u.re ∧ u.im≤r.im} from ⟨hre,him⟩) hr
    have hconv : Convex ℝ {v : ℂ | v.im<B} := by
      intro a ha b hb α β hα hβ hsum
      simpa only [Set.mem_setOf_eq,mem_Iio,Complex.add_im,Complex.smul_im,smul_eq_mul] using!
        (convex_Iio B) ha hb hα hβ hsum
    have hupper := hconv.segment_subset hu.2.2 hiB hr
    exact ⟨D.mem_of_re_eq_of_im_ge hu.1 hup.1 hup.2,by rw [hup.1];exact hu.2.1,hupper⟩
  have hzP := hv z p hz rfl hzy hYB
  have hwQ := hv w q hw rfl hwy hYB
  have hp : p∈{u : ℂ | u.re∈Ioo 0 A ∧ u.im∈Ioo (B/2) B} := ⟨⟨hz.1.1,hz.2.1⟩,hYH,hYB⟩
  have hq : q∈{u : ℂ | u.re∈Ioo 0 A ∧ u.im∈Ioo (B/2) B} := ⟨⟨hw.1.1,hw.2.1⟩,hYH,hYB⟩
  have hPQ : JoinedIn (D.domainBox A B) p q :=
    (JoinedIn.of_segment_subset ((convex_complex_box 0 A (B/2) B).segment_subset hp hq)).mono
      (D.top_box_subset_domain hshort)
  exact (hzP.trans hPQ).trans hwQ.symm

theorem isPathConnected_domainBox {A B : ℝ} (hA : 0<A) (hB : 0<B)
    (hshort : ∀j,D.position j<A→D.height j<B/2) : IsPathConnected (D.domainBox A B) := by
  let c : ℂ := ⟨A/2,3*B/4⟩
  have hc : c∈D.domainBox A B := D.top_box_subset_domain hshort
    ⟨⟨by change 0<A/2;linarith,by change A/2<A;linarith⟩,
      ⟨by change B/2<3*B/4;linarith,by change 3*B/4<B;linarith⟩⟩
  exact ⟨c,hc,fun z hz=>D.joinedIn_domainBox hB hshort hc hz⟩

theorem isPreconnectedApproachAt_origin : IsPreconnectedApproachAt D.domain 0 := by
  apply isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
  intro ε hε
  let B := ε/4
  have hB : 0<B := by dsimp [B];positivity
  obtain ⟨A0,hA0,hshort0⟩ := D.exists_narrow_no_tall_slit (by linarith : 0<B/2)
  let A := min A0 (ε/4)
  have hA : 0<A := lt_min hA0 (by positivity)
  have hshort : ∀j,D.position j<A→D.height j<B/2 := fun j hj=>hshort0 j (hj.trans_le (min_le_left _ _))
  have hsub : D.domainBox A B⊆D.domain∩ball (0:ℂ) ε := by
    intro z hz
    refine ⟨hz.1,?_⟩
    rw [mem_ball,dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz.1.1,abs_of_pos hz.1.2.1] at hn
    have hAle : A≤ε/4 := min_le_right _ _
    dsimp [B] at hz
    linarith [hz.2.1,hz.2.2]
  have hsmall : D.domain∩ball (0:ℂ) (min A B)⊆D.domainBox A B := by
    intro z hz
    have hn : ‖z‖<min A B := by simpa only [mem_ball,dist_zero_right] using hz.2
    exact ⟨hz.1,((Complex.re_le_norm z).trans_lt hn).trans_le (min_le_left _ _),
      ((Complex.im_le_norm z).trans_lt hn).trans_le (min_le_right _ _)⟩
  exact ⟨min A B,lt_min hA hB,D.domainBox A B,hsub,(D.isPathConnected_domainBox hA hB hshort).isConnected.isPreconnected,hsmall⟩

#print axioms exists_narrow_no_tall_slit
#print axioms isPathConnected_domainBox
#print axioms isPreconnectedApproachAt_origin

end Data

end Cantor.InverseSpectral.Comb
