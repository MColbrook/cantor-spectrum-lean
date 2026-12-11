module

public import Cantor.InverseSpectral.Comb.Domain
public import Cantor.InverseSpectral.Comb.Connected

/-! # The actual full symmetric slit half-plane

Reflect the prescribed positive slits into the negative half-plane.
The positive imaginary axis stays inside the domain. Summable heights
make the actual slits locally finite in the upper half-plane, so the
symmetric domain is open even when their bases accumulate at zero.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Filter Metric
open scoped Topology BigOperators

variable {J : Type*} (D : Comb.Data J)

def signedPosition (p : J × Bool) : ℝ := if p.2 then D.position p.1 else -D.position p.1

def symmetricDomain : Set ℂ :=
  {z | 0 < z.im ∧ ∀ p : J × Bool, z.re = D.signedPosition p → D.height p.1 < z.im}

def symmetricUpperSlit (p : J × Bool) : Set Comb.Upper :=
  {z | z.val.re = D.signedPosition p ∧ z.val.im ≤ D.height p.1}

theorem isClosed_symmetricUpperSlit (p : J × Bool) : IsClosed (D.symmetricUpperSlit p) :=
  (isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
    (isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const)

theorem finite_tall_signed_slits {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    {p : J × Bool | epsilon ≤ D.height p.1}.Finite := by
  have h := (D.finite_tall_slits hepsilon).prod (Set.toFinite (univ : Set Bool))
  exact h.subset (fun p hp => ⟨hp,mem_univ p.2⟩)

theorem locallyFinite_symmetricUpperSlit : LocallyFinite D.symmetricUpperSlit := by
  intro z
  let U : Set Comb.Upper := {w | z.val.im/2 < w.val.im}
  have hU : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)
  have hz : z ∈ U := by
    change z.val.im/2 < z.val.im
    have hp : 0 < z.val.im := z.property
    linarith
  refine ⟨U,hU.mem_nhds hz,?_⟩
  apply (D.finite_tall_signed_slits (by linarith [z.property] : 0 < z.val.im/2)).subset
  intro p hp
  obtain ⟨w,hwS,hwU⟩ := hp
  exact hwU.le.trans hwS.2

theorem isOpen_symmetricDomain : IsOpen D.symmetricDomain := by
  let S : Set Comb.Upper := (⋃ p, D.symmetricUpperSlit p)ᶜ
  have hS : IsOpen S :=
    (D.locallyFinite_symmetricUpperSlit.isClosed_iUnion D.isClosed_symmetricUpperSlit).isOpen_compl
  have hUpper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have himage : IsOpen (Subtype.val '' S) := hUpper.isOpenMap_subtypeVal S hS
  have heq : Subtype.val '' S = D.symmetricDomain := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,fun p hp => ?_⟩
      by_contra hn
      exact hw (mem_iUnion.mpr ⟨p,hp,le_of_not_gt hn⟩)
    · rintro ⟨hz,havoid⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      intro h
      obtain ⟨p,hp⟩ := mem_iUnion.mp h
      exact (havoid p hp.1).not_ge hp.2
  rwa [heq] at himage

theorem signedPosition_ne_zero (p : J × Bool) : D.signedPosition p ≠ 0 := by
  dsimp only [signedPosition]
  split_ifs
  · exact (D.position_pos p.1).ne'
  · exact neg_ne_zero.mpr (D.position_pos p.1).ne'

theorem imaginary_mem_symmetricDomain {t : ℝ} (ht : 0 < t) : (t:ℂ)*I ∈ D.symmetricDomain := by
  refine ⟨by simpa using ht,fun p hp => False.elim ?_⟩
  have hz : D.signedPosition p = 0 := by simpa using hp.symm
  exact D.signedPosition_ne_zero p hz

theorem symmetricDomain_positive_iff {z : ℂ} (hz : 0 < z.re) :
    z ∈ D.symmetricDomain ↔ z ∈ D.domain := by
  constructor
  · rintro ⟨him,h⟩
    exact ⟨hz,him,fun j hj => h (j,true) (by simpa only [signedPosition,if_true] using hj)⟩
  · rintro ⟨hr,him,h⟩
    refine ⟨him,fun p hp => ?_⟩
    rcases p with ⟨j,b⟩
    cases b
    · have hpos := D.position_pos j
      simp only [signedPosition,Bool.false_eq_true,if_false] at hp
      linarith
    · exact h j (by simpa only [signedPosition,if_true] using hp)

theorem mem_symmetricDomain_of_re_eq_of_im_ge {z w : ℂ}
    (hz : z ∈ D.symmetricDomain) (hre : w.re = z.re) (him : z.im ≤ w.im) :
    w ∈ D.symmetricDomain :=
  ⟨hz.1.trans_le him,fun p hp => (hz.2 p (hre ▸ hp)).trans_le him⟩

theorem symmetric_top_strip_subset : {z : ℂ | (∑' j, D.height j) < z.im} ⊆ D.symmetricDomain := by
  intro z hz
  exact ⟨D.total_height_nonneg.trans_lt hz,fun p hp => (D.height_le_total p.1).trans_lt hz⟩

#print axioms finite_tall_signed_slits
#print axioms locallyFinite_symmetricUpperSlit
#print axioms isOpen_symmetricDomain
#print axioms signedPosition_ne_zero
#print axioms imaginary_mem_symmetricDomain
#print axioms symmetricDomain_positive_iff
#print axioms mem_symmetricDomain_of_re_eq_of_im_ge
#print axioms symmetric_top_strip_subset

end Cantor.InverseSpectral.Comb.Data
