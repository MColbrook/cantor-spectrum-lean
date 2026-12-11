module

public import Cantor.InverseSpectral.Realization.Boundary.OriginalComb
public import Cantor.InverseSpectral.Realization.Boundary.BoundaryGrowth
public import Cantor.InverseSpectral.Comb.Boundary

/-! # Exact axes and boundary image of the actual infinite spectral map

This elementary assembly uses actual complementary gaps. The intermediate
value theorem first reaches each prescribed real part. If the selected
point is inside a gap, its genuine left endpoint has the same real part
and zero imaginary part. Thus the positive real axis is reached without
assuming boundary injectivity or properness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Cantor.MainAssembly
open scoped Topology

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E) {A : ℂ→ℂ} (Pi : Comb.Data ℕ)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hAc : ContinuousOn A {z : ℂ|0≤z.im}) (hzero : A 0=0)
  (hzeroE : ∀x∈E,(A (x:ℂ)).im=0)
  (hgap : ∀j,(fun x : ℝ => A (x:ℂ)) '' Icc (enum j).left (enum j).right=
    {z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j})

include hE hmin hU hAc hzero hzeroE hgap

theorem exists_positive_spectral_boundary_value
    (hgrowth : Tendsto (fun x : ℝ => (A (x:ℂ)).re) atTop atTop)
    {r : ℝ} (hr : 0≤r) : ∃x : ℝ,0≤x ∧ A (x:ℂ)=(r:ℂ) := by
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (hgrowth.eventually_ge_atTop r)
  let X : ℝ := max R 0
  have hX : 0≤X := le_max_right _ _
  have hc : ContinuousOn (fun x : ℝ => (A (x:ℂ)).re) (Icc 0 X) :=
    (Complex.continuous_re.comp (hAc.comp_continuous Complex.continuous_ofReal (by simp))).continuousOn
  have hmem : r∈Icc (A ((0:ℝ):ℂ)).re (A (X:ℂ)).re := by
    simp only [Complex.ofReal_zero,hzero,Complex.zero_re,mem_Icc]
    exact ⟨hr,hR X (le_max_left _ _)⟩
  obtain ⟨x,hx,hval⟩ := intermediate_value_Icc hX hc hmem
  by_cases hxE : x∈E
  · refine ⟨x,hx.1,Complex.ext ?_ ?_⟩
    · simpa using hval
    · simpa using hzeroE x hxE
  · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx.1 hxE
    let j : ℕ := enum.symm g
    have hej : enum j=g := enum.apply_symm_apply g
    have himage := hgap j
    have hxin : x∈Icc (enum j).left (enum j).right := by simpa only [hej] using Ioo_subset_Icc_self hg
    have hAx : A (x:ℂ)∈{z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j} := by
      rw [←himage]
      exact ⟨x,hxin,rfl⟩
    have hleft : A ((enum j).left:ℂ)∈{z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j} := by
      rw [←himage]
      exact ⟨(enum j).left,⟨le_rfl,(enum j).left_lt_right.le⟩,rfl⟩
    refine ⟨(enum j).left,hmin.2 (enum j).left_mem,Complex.ext ?_ ?_⟩
    · simpa using hleft.1.trans (hAx.1.symm.trans hval)
    · simpa using hzeroE (enum j).left (enum j).left_mem

theorem range_spectral_boundary_eq_comb
    (hnegative : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0)
    (hnonneg : ∀x : ℝ,0≤(A (x:ℂ)).re ∧ 0≤(A (x:ℂ)).im)
    (hgrowth : Tendsto (fun x : ℝ => (A (x:ℂ)).re) atTop atTop)
    (hnegativeRange : ∀r : ℝ,0≤r → ∃x : ℝ,x≤0 ∧ A (x:ℂ)=(r:ℂ)*I) :
    Set.range (fun x : ℝ => A (x:ℂ))=Pi.boundary := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    by_cases hx : 0≤x
    · by_cases hxE : x∈E
      · exact Or.inl (Or.inl ⟨(hnonneg x).1,hzeroE x hxE⟩)
      · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx hxE
        let j : ℕ := enum.symm g
        have hej : enum j=g := enum.apply_symm_apply g
        have hm : A (x:ℂ)∈{z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j} := by
          rw [←hgap j]
          exact ⟨x,by simpa only [hej] using Ioo_subset_Icc_self hg,rfl⟩
        by_cases him : (A (x:ℂ)).im=0
        · exact Or.inl (Or.inl ⟨(hnonneg x).1,him⟩)
        · exact Or.inr ⟨lt_of_le_of_ne hm.2.1 (Ne.symm him),j,hm.1,hm.2.2⟩
    · exact Or.inl (Or.inr ⟨hnegative x (le_of_not_ge hx),(hnonneg x).2⟩)
  · intro hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨x,_,hx⟩ := exists_positive_spectral_boundary_value enum Pi hE hmin hU hAc hzero hzeroE hgap hgrowth hz.1
      refine ⟨x,hx.trans ?_⟩
      exact Complex.ext (by simp) (by simpa using hz.2.symm)
    · obtain ⟨x,_,hx⟩ := hnegativeRange z.im hz.2
      refine ⟨x,hx.trans ?_⟩
      apply Complex.ext
      · simpa using hz.1.symm
      · simp
    · obtain ⟨hzi,j,hre,hhi⟩ := hz
      have hm : z∈(fun x : ℝ => A (x:ℂ)) '' Icc (enum j).left (enum j).right := by
        rw [hgap j]
        exact ⟨hre,hzi.le,hhi⟩
      obtain ⟨x,_,hx⟩ := hm
      exact ⟨x,hx⟩

theorem spectral_frontier_image
    (hrange : Set.range (fun x : ℝ => A (x:ℂ))=Pi.boundary) :
    A '' frontier upperHalfPlaneSet=frontier Pi.domain := by
  have hfront : frontier upperHalfPlaneSet={z : ℂ|z.im=0} := by
    rw [isOpen_upperHalfPlaneSet.frontier_eq,Complex.closure_setOfPred_lt_im]
    ext z
    change (0≤z.im ∧ ¬0<z.im)↔z.im=0
    constructor
    · intro h;linarith
    · intro h;simp [h]
  rw [hfront,Pi.frontier_domain]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simpa using hz)
    rw [heq,←hrange]
    exact mem_range_self z.re
  · intro hw
    rw [←hrange] at hw
    obtain ⟨x,rfl⟩ := hw
    exact ⟨(x:ℂ),by simp,rfl⟩

#print axioms exists_positive_spectral_boundary_value
#print axioms range_spectral_boundary_eq_comb
#print axioms spectral_frontier_image

end Cantor.InverseSpectral.Realization.Boundary
