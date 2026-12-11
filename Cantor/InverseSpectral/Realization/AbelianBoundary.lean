module

public import Cantor.InverseSpectral.Realization.AbelianDifferential
public import Cantor.InverseSpectral.Realization.CriticalSigns

/-! # Actual boundary directions of the finite Abelian differentials

The principal hyperelliptic branch has direction `-I` times the actual
sheet sign on each physical gap. The real density is the already proved
inverse square root of the curve polynomial. These are boundary values of
the actual holomorphic differentials, not prescribed boundary data.

Attribution: the continuation and density argument reuses the canonical
TauCeti Schwarz--Christoffel edge continuation proof.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_inverseCurveRoot_of_no_endpoint {x : ℝ}
    (hx : ∀u, D.abelianExponent u≠0 → D.criticalPrevertex u≠x) :
    Tendsto D.inverseCurveRoot (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)*
        (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ))) := by
  have hdiff := differentiableAt_schwarzChristoffelContinuedIntegrand
    D.criticalPrevertex D.abelianExponent (c:=x) (z:=(x:ℂ)) (by
      intro u hu
      by_cases hle : D.criticalPrevertex u≤x
      · simp only [if_pos hle]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
          simp only [Complex.sub_re,Complex.ofReal_re]
          exact sub_pos.mpr (lt_of_le_of_ne hle (hx u hu))))
      · simp only [if_neg hle]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
          simp only [Complex.sub_re,Complex.ofReal_re]
          exact sub_pos.mpr (lt_of_not_ge hle))))
  have hvalue := schwarzChristoffelContinuedIntegrand_ofReal
    D.criticalPrevertex D.abelianExponent (c:=x) (x:=x)
    (fun u hu hle => lt_of_le_of_ne hle (hx u hu))
    (fun _ _ hlt => hlt)
  have hcont : Tendsto (schwarzChristoffelContinuedIntegrand D.criticalPrevertex D.abelianExponent x)
      (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (schwarzChristoffelContinuedIntegrand D.criticalPrevertex D.abelianExponent x (x:ℂ))) :=
    hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hcont.const_mul
    (Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I))
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (schwarzChristoffelIntegrand_eq_exp_mul_continued
    D.criticalPrevertex D.abelianExponent x hz).symm

theorem abelianPrevertex_ne_gap (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    ∀u, D.abelianExponent u≠0 → D.criticalPrevertex u≠x := by
  intro u hu heq
  cases u with
  | none =>
    have hpos := (D.left_pos j).trans hx.1
    simp only [criticalPrevertex] at heq
    linarith
  | some u =>
    obtain ⟨k,i⟩ := u
    by_cases hkj : k=j
    · subst k
      fin_cases i
      · simp only [criticalPrevertex] at heq
        norm_num at heq
        exact (ne_of_lt hx.1) heq
      · norm_num [abelianExponent] at hu
      · simp only [criticalPrevertex] at heq
        norm_num at heq
        exact (ne_of_lt hx.2) heq.symm
    · rcases lt_or_gt_of_ne hkj with hlo|hhi
      · have h := (D.criticalPrevertex_some_mem k i).2.trans_lt (D.separated k j hlo)
        rw [heq] at h
        linarith [hx.1]
      · have h := (D.separated j k hhi).trans_le (D.criticalPrevertex_some_mem k i).1
        rw [heq] at h
        linarith [hx.2]

theorem exp_abelianEdgeAngle_eq (x : ℝ) :
    Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)=
      (if x<0 then -I else 1)*∏k : Fin N,
        ((if x<D.left k then -I else 1)*(if x<D.right k then -I else 1)) := by
  have he : Complex.exp (((-Real.pi/2:ℝ):ℂ)*I)= -I := by
    rw [Complex.exp_mul_I]
    simp [neg_div]
  have hsum : (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x:ℂ)*I=
      ∑u : Option (Fin N×Fin 3),
        ((Real.pi:ℂ)*(if x<D.criticalPrevertex u then (D.abelianExponent u:ℂ) else 0))*I := by
    rw [schwarzChristoffelEdgeAngle_eq_sum_filter,Finset.sum_filter,
      Complex.ofReal_mul,Complex.ofReal_sum,
      Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp
  rw [hsum,Complex.exp_sum]
  simp only [Fintype.prod_option,Fintype.prod_prod_type]
  have hneg : ∀p : Prop, [Decidable p] →
      Complex.exp (((Real.pi:ℂ)*(if p then ((-1/2:ℝ):ℂ) else 0))*I)=
        if p then -I else 1 := by
    intro p _
    by_cases hp : p
    · rw [if_pos hp,if_pos hp]
      convert he using 1 <;> push_cast <;> ring
    · simp [hp]
  simp only [criticalPrevertex,abelianExponent]
  rw [hneg]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have he' : Complex.exp ((Real.pi:ℂ)*(-1/2)*I)= -I := by
    convert he using 1 <;> push_cast <;> ring
  by_cases ha : x<D.left k <;> by_cases hb : x<D.right k <;>
    simp [Fin.prod_univ_succ,ha,hb,he']

theorem exp_abelianEdgeAngle_gap (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    Complex.exp (schwarzChristoffelEdgeAngle D.criticalPrevertex D.abelianExponent x*I)=
      -I*(D.criticalGapSign j:ℂ) := by
  have hx0 : ¬x<0 := not_lt.mpr ((D.left_pos j).trans hx.1).le
  rw [D.exp_abelianEdgeAngle_eq,if_neg hx0,one_mul]
  have hown : ((if x<D.left j then -I else 1)*(if x<D.right j then -I else 1))= -I := by
    simp [not_lt.mpr hx.1.le,hx.2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),hown,criticalGapSign,
    Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hkj := (Finset.mem_erase.mp hk).1
  by_cases hlt : k<j
  · have hb : D.right k<x := (D.separated k j hlt).trans hx.1
    have ha : D.left k<x := (D.width_pos k).trans hb
    simp [hlt,not_lt.mpr ha.le,not_lt.mpr hb.le]
  · have hgt : j<k := lt_of_le_of_ne (le_of_not_gt hlt) hkj.symm
    have ha : x<D.left k := hx.2.trans (D.separated j k hgt)
    have hb : x<D.right k := ha.trans (D.width_pos k)
    simp [hlt,ha,hb]

theorem tendsto_inverseCurveRoot_gap (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    Tendsto D.inverseCurveRoot (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (-I*(D.criticalGapSign j:ℂ)*
        (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ))) := by
  simpa only [D.exp_abelianEdgeAngle_gap j hx] using
    D.tendsto_inverseCurveRoot_of_no_endpoint (D.abelianPrevertex_ne_gap j hx)

#print axioms tendsto_inverseCurveRoot_of_no_endpoint
#print axioms abelianPrevertex_ne_gap
#print axioms exp_abelianEdgeAngle_eq
#print axioms exp_abelianEdgeAngle_gap
#print axioms tendsto_inverseCurveRoot_gap

end Cantor.InverseSpectral.Realization.FiniteGapData
