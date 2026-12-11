module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Linarith

/-! # The actual summable-height quadrant comb domain

Slits have distinct positive horizontal positions and nonnegative summable
heights. Their positions need not be globally ordered. On the open upper
half-plane the slits are locally finite, so the actual domain is open.
These are generic conformal foundations; deriving these data from a general
homogeneous spectrum remains a separate theorem.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Complex Set Filter
open scoped Topology BigOperators

structure Data (J : Type*) where
  position : J→ℝ
  height : J→ℝ
  position_pos : ∀ j, 0<position j
  position_injective : Function.Injective position
  height_nonneg : ∀ j, 0≤height j
  height_summable : Summable height

abbrev Upper := {z : ℂ // 0<z.im}

namespace Data

variable {J : Type*} (D : Data J)

def domain : Set ℂ :=
  {z | 0<z.re ∧ 0<z.im ∧ ∀ j, z.re=D.position j → D.height j<z.im}

def upperSlit (j : J) : Set Upper :=
  {z | z.val.re=D.position j ∧ z.val.im≤D.height j}

theorem isClosed_upperSlit (j : J) : IsClosed (D.upperSlit j) :=
  (isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
    (isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const)

theorem finite_tall_slits {epsilon : ℝ} (hepsilon : 0<epsilon) :
    {j | epsilon≤D.height j}.Finite := by
  have hevent : ∀ᶠ j in cofinite, D.height j<epsilon :=
    D.height_summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hepsilon)
  simpa only [not_lt] using eventually_cofinite.mp hevent

theorem locallyFinite_upperSlit : LocallyFinite D.upperSlit := by
  intro z
  let U : Set Upper := {w | z.val.im/2<w.val.im}
  have hU : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)
  have hz : z∈U := by dsimp [U]; linarith [z.property]
  refine ⟨U,hU.mem_nhds hz,?_⟩
  apply (D.finite_tall_slits (by linarith [z.property] : 0<z.val.im/2)).subset
  intro j hj
  obtain ⟨w,hwS,hwU⟩ := hj
  exact hwU.le.trans hwS.2

theorem isOpen_domain : IsOpen D.domain := by
  let S : Set Upper := {z | 0<z.val.re} ∩ (⋃ j, D.upperSlit j)ᶜ
  have hS : IsOpen S :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
      ((D.locallyFinite_upperSlit.isClosed_iUnion D.isClosed_upperSlit).isOpen_compl)
  have hUpper : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have himage : IsOpen (Subtype.val '' S) := hUpper.isOpenMap_subtypeVal S hS
  have heq : Subtype.val '' S=D.domain := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1,w.property,?_⟩
      intro j hj
      by_contra h
      exact hw.2 (mem_iUnion.mpr ⟨j,hj,le_of_not_gt h⟩)
    · intro hz
      refine ⟨⟨z,hz.2.1⟩,⟨hz.1,?_⟩,rfl⟩
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact (hz.2.2 j hj.1).not_ge hj.2
  rwa [heq] at himage

theorem height_le_total (j : J) : D.height j≤∑' k, D.height k := by
  simpa only [Finset.sum_singleton] using
    D.height_summable.sum_le_tsum ({j}:Finset J) (fun k _ => D.height_nonneg k)

theorem total_height_nonneg : 0≤∑' j, D.height j := tsum_nonneg D.height_nonneg

theorem mem_of_re_eq_of_im_ge {z w : ℂ} (hz : z∈D.domain)
    (hre : w.re=z.re) (him : z.im≤w.im) : w∈D.domain := by
  refine ⟨hre.symm ▸ hz.1,hz.2.1.trans_le him,?_⟩
  intro j hj
  exact (hz.2.2 j (hre ▸ hj)).trans_le him

theorem not_mem_of_re_eq_of_im_le {z w : ℂ} (hz : z∉D.domain)
    (hre : w.re=z.re) (him : w.im≤z.im) : w∉D.domain :=
  fun hw => hz (D.mem_of_re_eq_of_im_ge hw hre.symm him)

theorem top_strip_subset : {z : ℂ | 0<z.re ∧ (∑' j, D.height j)<z.im}⊆D.domain := by
  intro z hz
  exact ⟨hz.1,D.total_height_nonneg.trans_lt hz.2,
    fun j _ => (D.height_le_total j).trans_lt hz.2⟩

theorem nonempty_domain : D.domain.Nonempty := by
  refine ⟨1+(((∑' j, D.height j)+1:ℝ):ℂ)*I,D.top_strip_subset ?_⟩
  change (0:ℝ) < _ ∧ (∑' j, D.height j) < _
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
    Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,mul_one,zero_add]
  exact ⟨by norm_num,by linarith⟩

#print axioms finite_tall_slits
#print axioms locallyFinite_upperSlit
#print axioms isOpen_domain
#print axioms height_le_total
#print axioms mem_of_re_eq_of_im_ge
#print axioms top_strip_subset
#print axioms nonempty_domain

end Data
end Cantor.InverseSpectral.Comb
