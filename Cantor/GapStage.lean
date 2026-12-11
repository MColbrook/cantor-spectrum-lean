module

public import Cantor.Merging
public import Cantor.Covers
public import Cantor.CoverAsymptotics
public import Cantor.GapMeasures

/-!
# One complete stage of the homogeneous Cantor construction

This file constructs the new gaps at a stage of Theorem 3.1 of the supplied
manuscript. It uses the exact covering condition and the proved merging lemma.
No existence property of the desired Cantor set is an assumption. Old gaps
can be any finite family: the positive endpoint buffer is sufficient to keep
each new gap inside [0,1] and separated from every old gap.
-/

@[expose] public section

noncomputable section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology Pointwise

/-- The remaining closed subset of [0,1] after finitely many open gaps. -/
def gapRemaining (F : Finset Merging.Interval) : Set ℝ :=
  Icc 0 1 \ ⋃ I ∈ F, I.carrier

/-- Both exterior endpoints and every previous gap endpoint. -/
def gapEndpoints (F : Finset Merging.Interval) : Finset ℝ :=
  insert 0 (insert 1 (F.image Merging.Interval.left ∪ F.image Merging.Interval.right))

theorem zero_mem_gapEndpoints (F : Finset Merging.Interval) : 0 ∈ gapEndpoints F := by
  classical
  exact Finset.mem_insert_self ..

theorem one_mem_gapEndpoints (F : Finset Merging.Interval) : 1 ∈ gapEndpoints F := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

theorem left_mem_gapEndpoints {F : Finset Merging.Interval} {J : Merging.Interval}
    (hJ : J ∈ F) : J.left ∈ gapEndpoints F := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hJ))))

theorem right_mem_gapEndpoints {F : Finset Merging.Interval} {J : Merging.Interval}
    (hJ : J ∈ F) : J.right ∈ gapEndpoints F := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hJ))))

/-- Reflect and translate a closed cover interval, then enlarge it by rho/2
at each end. Sorting the endpoints makes the definition total. -/
def reflectedCoverInterval (t rho : ℝ) (hrho : 0 < rho) (p : ℝ×ℝ) : Merging.Interval where
  left := t-max p.1 p.2-rho/2
  right := t-min p.1 p.2+rho/2
  proper := by have h : min p.1 p.2 ≤ max p.1 p.2 := min_le_max; linarith

theorem reflectedCoverInterval_length {t rho : ℝ} (hrho : 0 < rho) {p : ℝ×ℝ}
    (hp : p.1 ≤ p.2) (hlen : p.2-p.1 ≤ rho) :
    (reflectedCoverInterval t rho hrho p).length ≤ 2*rho := by
  dsimp [reflectedCoverInterval,Merging.Interval.length]
  rw [max_eq_right hp,min_eq_left hp]
  linarith

theorem mem_reflectedCoverInterval {t rho d : ℝ} (hrho : 0 < rho) {p : ℝ×ℝ}
    (hp : d ∈ Icc p.1 p.2) : t-d ∈ (reflectedCoverInterval t rho hrho p).carrier := by
  have hpp : p.1 ≤ p.2 := hp.1.trans hp.2
  change t-max p.1 p.2-rho/2 < t-d ∧ t-d < t-min p.1 p.2+rho/2
  rw [max_eq_right hpp,min_eq_left hpp]
  constructor <;> linarith [hp.1,hp.2]

/-- The endpoint buffer follows from one protected point in a short interval.
The inequalities are strict, as in the manuscript's stage smallness choice. -/
theorem interval_endpoint_protection {I : Merging.Interval} {z p h L tau : ℝ}
    (hz : z ∈ I.carrier) (htau : 0 ≤ tau) (hlen : I.length ≤ L)
    (hsmall : (1+tau)*L < h) (hdist : h < dist z p) :
    tau*I.length < I.left-p ∨ tau*I.length < p-I.right := by
  have hmul := mul_le_mul_of_nonneg_left hlen htau
  have hlen_def : I.length=I.right-I.left := rfl
  by_cases hpz : p ≤ z
  · left
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hpz)] at hdist
    nlinarith [hz.2]
  · right
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hpz))] at hdist
    nlinarith [hz.1]

theorem protected_unit_buffers {I : Merging.Interval} {z tau : ℝ}
    (hz : z ∈ I.carrier) (hz01 : z ∈ Icc 0 1) (htau : 1 ≤ tau)
    (hzero : tau*I.length < I.left-0 ∨ tau*I.length < 0-I.right)
    (hone : tau*I.length < I.left-1 ∨ tau*I.length < 1-I.right) :
    0 < I.left ∧ I.right < 1 ∧ tau*I.length ≤ I.left ∧ tau*I.length ≤ 1-I.right := by
  have hpos : 0 < tau*I.length := mul_pos (by linarith) I.length_pos
  have hleft : tau*I.length < I.left := by
    rcases hzero with hzero | hzero
    · linarith
    · linarith [hz.2,hz01.1]
  have hright : tau*I.length < 1-I.right := by
    rcases hone with hone | hone
    · linarith [hz.1,hz01.2]
    · exact hone
  exact ⟨by linarith,by linarith,hleft.le,hright.le⟩

theorem protected_old_gap_separation {I J : Merging.Interval} {z tau : ℝ}
    (hz : z ∈ I.carrier) (hzJ : z ∉ J.carrier) (htau : 1 ≤ tau)
    (hleft : tau*I.length < I.left-J.left ∨ tau*I.length < J.left-I.right)
    (hright : tau*I.length < I.left-J.right ∨ tau*I.length < J.right-I.right) :
    tau*I.length ≤ I.gap J := by
  have hpos : 0 < tau*I.length := mul_pos (by linarith) I.length_pos
  by_cases hzleft : z ≤ J.left
  · rcases hleft with hleft | hleft
    · exact False.elim (by linarith [hz.1])
    · exact hleft.le.trans (I.right_order_gap_le J)
  · have hzright : J.right ≤ z := by
      by_contra h
      exact hzJ ⟨lt_of_not_ge hzleft,lt_of_not_ge h⟩
    rcases hright with hright | hright
    · exact hright.le.trans (I.left_sub_right_le_gap J)
    · exact False.elim (by linarith [hz.2])

/-- The full choice and construction at one stage. The stage index is zero
based, so the paper's stage number is `n+1`, giving separation `2^(n+5)*m`. -/
theorem exists_gap_stage {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hDcompact : IsCompact D) (_hDnonempty : D.Nonempty)
    (hcovers : IntervalCovers D M rho) (hM : ∀ j, 1 ≤ M j)
    (hrho : ∀ j, 0 < rho j)
    (hratio : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j:ℝ)+1))^2) atTop atTop)
    (F : Finset Merging.Interval) (n : ℕ) {a b epsilon : ℝ}
    (hab : a < b) (hepsilon : 0 < epsilon) :
    ∃ t ∈ Ioo a b, ∃ m : ℕ, 1 ≤ m ∧ ∃ G : Finset Merging.Interval,
      G.card ≤ m ∧
      (∑ I ∈ G, I.length) < epsilon ∧
      (∀ I ∈ G, 0 < I.left ∧ I.right < 1 ∧
        ((2:ℝ)^(n+5)*m)*I.length ≤ I.left ∧
        ((2:ℝ)^(n+5)*m)*I.length ≤ 1-I.right) ∧
      (∀ I ∈ G, ∀ J ∈ G, I ≠ J →
        ((2:ℝ)^(n+5)*m)*min I.length J.length ≤ I.gap J) ∧
      (∀ I ∈ G, ∀ J ∈ F, ((2:ℝ)^(n+5)*m)*I.length ≤ I.gap J) ∧
      (∀ I ∈ G, ∃ z ∈ I.carrier,
        z ∈ (fun d : ℝ => t-d) '' D ∧ z ∈ gapRemaining F) ∧
      t ∉ D + (gapRemaining F \ ⋃ I ∈ G, I.carrier) := by
  classical
  have hDnull : volume D=0 := volume_eq_zero_of_interval_covers hcovers
    (fun j => (hrho j).le) (cover_mass_tendsto_zero hM hrho hratio)
  let P := gapEndpoints F
  obtain ⟨t,ht,htavoid⟩ := exists_target_avoiding_endpoints hDnull P hab
  let T : Set ℝ := (fun d : ℝ => t-d) '' D
  have hTcompact : IsCompact T := hDcompact.image (continuous_const.sub continuous_id)
  have hTP : Disjoint T (P : Set ℝ) := by
    rw [disjoint_left]
    intro z hz hp
    obtain ⟨d,hd,hdz⟩ := hz
    exact htavoid ⟨d,hd,z,hp,by linarith⟩
  obtain ⟨h,hh,hdistance⟩ := exists_positive_endpoint_distance hTcompact P hTP
  let q : ℝ := (2:ℝ)^(n+5)
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq : 0 < q := by linarith
  obtain ⟨j,_hj,hcost,hlength⟩ := exists_stage_smallness hM hrho hratio hq hh hepsilon 0
  let tau : ℝ := q*(M j:ℝ)
  let L : ℝ := coverStageLength q (M j) (rho j)
  have hMj : (1:ℝ) ≤ M j := by exact_mod_cast hM j
  have htau : 1 ≤ tau := by dsimp [tau]; nlinarith
  have hsmall : (1+tau)*L < h := hcost
  obtain ⟨S,hScard,hSlen,hScover⟩ := hcovers j
  let reflect := reflectedCoverInterval t (rho j) (hrho j)
  let raw := S.image reflect
  let chosen := raw.filter (fun I => (I.carrier ∩ (T ∩ gapRemaining F)).Nonempty)
  have hchosenCard : chosen.card ≤ M j :=
    (Finset.card_filter_le ..).trans (Finset.card_image_le.trans hScard)
  have hchosenLen : ∀ I ∈ chosen, I.length ≤ 2*rho j := by
    intro I hI
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hI).1
    exact reflectedCoverInterval_length (hrho j) (hSlen p hp).1 (hSlen p hp).2
  have hchosenCover : T ∩ gapRemaining F ⊆ ⋃ I ∈ chosen, I.carrier := by
    intro z hz
    obtain ⟨d,hd,hdz⟩ := hz.1
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hScover hd)
    obtain ⟨hp,hdp⟩ := mem_iUnion.mp hp
    have hzI : z ∈ (reflect p).carrier := by
      rw [← hdz]
      exact mem_reflectedCoverInterval (hrho j) hdp
    have hmem : reflect p ∈ chosen := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem reflect hp,⟨z,hzI,hz⟩⟩
    exact mem_iUnion.mpr ⟨reflect p,mem_iUnion.mpr ⟨hmem,hzI⟩⟩
  obtain ⟨G,hGcard,hGcover,hGsupport,hGsep,_hGpoint,_hGdisjoint,hGsum⟩ :=
    Merging.merging chosen hchosenCard (by linarith [hrho j] : 0 < 2*rho j) htau hchosenLen
  have hGsumL : (∑ I ∈ G, I.length) ≤ L := by
    simpa only [L,tau,coverStageLength,coverMergeExponent,Merging.exponent] using hGsum
  have hIlen : ∀ I ∈ G, I.length ≤ L := by
    intro I hI
    exact (Finset.single_le_sum (fun J _ => J.length_nonneg) hI).trans hGsumL
  have hwitness : ∀ I ∈ G, ∃ z ∈ I.carrier, z ∈ T ∧ z ∈ gapRemaining F := by
    intro I hI
    obtain ⟨J,hJ,hJI⟩ := hGsupport I hI
    obtain ⟨z,hzJ,hz⟩ := (Finset.mem_filter.mp hJ).2
    exact ⟨z,hJI hzJ,hz⟩
  have hprotect : ∀ I ∈ G, ∀ p ∈ P,
      tau*I.length < I.left-p ∨ tau*I.length < p-I.right := by
    intro I hI p hp
    obtain ⟨z,hzI,hzT,_hzB⟩ := hwitness I hI
    exact interval_endpoint_protection hzI (by linarith : 0 ≤ tau) (hIlen I hI)
      hsmall (hdistance z hzT p hp)
  have hunit : ∀ I ∈ G, 0 < I.left ∧ I.right < 1 ∧
      tau*I.length ≤ I.left ∧ tau*I.length ≤ 1-I.right := by
    intro I hI
    obtain ⟨z,hzI,_hzT,hzB⟩ := hwitness I hI
    exact protected_unit_buffers hzI hzB.1 htau
      (hprotect I hI 0 (zero_mem_gapEndpoints F))
      (hprotect I hI 1 (one_mem_gapEndpoints F))
  have hold : ∀ I ∈ G, ∀ J ∈ F, tau*I.length ≤ I.gap J := by
    intro I hI J hJ
    obtain ⟨z,hzI,_hzT,hzB⟩ := hwitness I hI
    have hzJ : z ∉ J.carrier := by
      intro hzJ
      exact hzB.2 (mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨hJ,hzJ⟩⟩)
    exact protected_old_gap_separation hzI hzJ htau
      (hprotect I hI J.left (left_mem_gapEndpoints hJ))
      (hprotect I hI J.right (right_mem_gapEndpoints hJ))
  have havoid : t ∉ D + (gapRemaining F \ ⋃ I ∈ G, I.carrier) := by
    rintro ⟨d,hd,z,hz,hdz⟩
    have hzT : z ∈ T := ⟨d,hd,by linarith⟩
    obtain ⟨I,hI⟩ := mem_iUnion.mp (hchosenCover ⟨hzT,hz.1⟩)
    obtain ⟨hI,hzI⟩ := mem_iUnion.mp hI
    obtain ⟨J,hJ,hIJ⟩ := hGcover I hI
    exact hz.2 (mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨hJ,hIJ hzI⟩⟩)
  exact ⟨t,ht,M j,hM j,G,hGcard,hGsumL.trans_lt hlength,hunit,hGsep,hold,hwitness,havoid⟩

#print axioms interval_endpoint_protection
#print axioms protected_unit_buffers
#print axioms protected_old_gap_separation
#print axioms exists_gap_stage

end Cantor
