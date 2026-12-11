module

public import Cantor.InverseSpectral.Comb.InfinityTails

/-! # The single actual approach of a quadrant comb to infinity

Outside a sufficiently large boundary rectangle the actual open domain
remains path connected: upward paths preserve the tail and meet a common
convex strip above every slit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex
open scoped BigOperators

theorem joinedIn_upward_set (S : Set ℂ) {H : ℝ} (hH : 0≤H)
    (hquad : ∀z∈S,0<z.re ∧ 0<z.im)
    (hup : ∀z∈S,∀w : ℂ,w.re=z.re→z.im≤w.im→w∈S)
    (htop : {z : ℂ | 0<z.re ∧ H<z.im}⊆S)
    {z w : ℂ} (hz : z∈S) (hw : w∈S) : JoinedIn S z w := by
  let Y := max z.im w.im+H+1
  let p : ℂ := ⟨z.re,Y⟩
  let q : ℂ := ⟨w.re,Y⟩
  have hY : H<Y := by dsimp [Y];linarith [(hquad z hz).2,le_max_left z.im w.im]
  have hzy : z.im≤Y := by dsimp [Y];linarith [le_max_left z.im w.im]
  have hwy : w.im≤Y := by dsimp [Y];linarith [le_max_right z.im w.im]
  have hzP : JoinedIn S z p := by
    apply JoinedIn.of_segment_subset
    intro u hu
    have hv := (convex_vertical_up z).segment_subset
      (show z∈{u : ℂ | u.re=z.re ∧ z.im≤u.im} from ⟨rfl,le_rfl⟩)
      (show p∈{u : ℂ | u.re=z.re ∧ z.im≤u.im} from ⟨rfl,hzy⟩) hu
    exact hup z hz u hv.1 hv.2
  have hwQ : JoinedIn S w q := by
    apply JoinedIn.of_segment_subset
    intro u hu
    have hv := (convex_vertical_up w).segment_subset
      (show w∈{u : ℂ | u.re=w.re ∧ w.im≤u.im} from ⟨rfl,le_rfl⟩)
      (show q∈{u : ℂ | u.re=w.re ∧ w.im≤u.im} from ⟨rfl,hwy⟩) hu
    exact hup w hw u hv.1 hv.2
  have hp : p∈{u : ℂ | 0<u.re ∧ H<u.im} := ⟨(hquad z hz).1,hY⟩
  have hq : q∈{u : ℂ | 0<u.re ∧ H<u.im} := ⟨(hquad w hw).1,hY⟩
  have hPQ : JoinedIn S p q :=
    (JoinedIn.of_segment_subset ((convex_top_strip H).segment_subset hp hq)).mono htop
  exact (hzP.trans hPQ).trans hwQ.symm

namespace Data

variable {J : Type*} (D : Comb.Data J)

def domainTail (R : ℝ) : Set ℂ := D.domain∩{z | R<z.re ∨ R<z.im}

theorem domainTail_upward {R : ℝ} {z w : ℂ} (hz : z∈D.domainTail R)
    (hre : w.re=z.re) (him : z.im≤w.im) : w∈D.domainTail R := by
  refine ⟨D.mem_of_re_eq_of_im_ge hz.1 hre him,?_⟩
  rcases hz.2 with hr | hi
  · exact Or.inl (hre.symm ▸ hr)
  · exact Or.inr (hi.trans_le him)

theorem top_strip_subset_domainTail {R : ℝ} (hR : (∑'j,D.height j)<R) :
    {z : ℂ | 0<z.re ∧ R<z.im}⊆D.domainTail R := by
  intro z hz
  exact ⟨D.top_strip_subset ⟨hz.1,hR.trans hz.2⟩,Or.inr hz.2⟩

theorem isPathConnected_domainTail {R : ℝ} (hR : (∑'j,D.height j)<R) :
    IsPathConnected (D.domainTail R) := by
  have hR0 : 0≤R := D.total_height_nonneg.trans hR.le
  let c : ℂ := ⟨1,R+1⟩
  have hc : c∈D.domainTail R := D.top_strip_subset_domainTail hR ⟨by norm_num,by change R<R+1;linarith⟩
  refine ⟨c,hc,?_⟩
  intro z hz
  exact joinedIn_upward_set (D.domainTail R) hR0
    (fun z hz=>⟨hz.1.1,hz.1.2.1⟩)
    (fun z hz w hre him=>D.domainTail_upward hz hre him)
    (D.top_strip_subset_domainTail hR) hc hz

#print axioms domainTail_upward
#print axioms isPathConnected_domainTail

end Data

end Cantor.InverseSpectral.Comb
