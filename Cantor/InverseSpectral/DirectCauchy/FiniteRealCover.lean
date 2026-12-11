module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1MassComparison
public import TauCeti.MeasureTheory.Covering.FiniteVitali

/-! # Constructed finite real covers with an actual uniform packing bound

Compactness constructs a finite radius-r cover. Canonical finite Vitali
selects pairwise disjoint balls whose triples still cover the compact
set. Their literal Lebesgue lengths bound the number of selected balls.
All selected centres remain in the original compact set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped BigOperators

theorem exists_finite_real_cover_with_packing_bound {S : Set ℝ} (hS : IsCompact S)
    {c R r : ℝ} (hsub : S⊆Icc (c-R) (c+R)) (hR : 0≤R) (hr : 0<r) :
    ∃J : Finset ℝ,(∀a∈J,a∈S) ∧ S⊆⋃a∈J,ball a (3*r) ∧
      (J:Set ℝ).PairwiseDisjoint (fun a => ball a r) ∧ (J.card:ℝ)*r≤R+r := by
  classical
  obtain ⟨B,hBS,hBfinite,hcover⟩ := hS.elim_finite_subcover_image
    (b:=S) (c:=fun a => ball a r) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_ball_self hr⟩)
  let I : Finset ℝ := hBfinite.toFinset
  obtain ⟨J,hJI,hdisjoint,htriple⟩ :=
    exists_disjoint_subfamily_covering_enlargement_ball_finset I (fun a : ℝ => a) (fun _ => r)
  have hcentres : ∀a∈J,a∈S := by
    intro a ha
    exact hBS (hBfinite.mem_toFinset.mp (hJI ha))
  have hcovered : S⊆⋃a∈J,ball a (3*r) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨b,hb,hbcover⟩ := htriple a (hBfinite.mem_toFinset.mpr ha)
    exact mem_iUnion₂.mpr ⟨b,hb,hbcover hxa⟩
  have hunion : (⋃a∈J,ball a r)⊆ball c (R+r) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
    have haI := hsub (hcentres a ha)
    have hac : dist a c≤R := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [haI.1,haI.2]
    apply mem_ball.mpr
    calc
      dist x c≤dist x a+dist a c := dist_triangle x a c
      _<r+R := add_lt_add_of_lt_of_le (mem_ball.mp hxa) hac
      _=R+r := add_comm _ _
  have hmass : volume.real (⋃a∈J,ball a r)=(J.card:ℝ)*(2*r) := by
    rw [measureReal_biUnion_finset hdisjoint (fun _ _ => measurableSet_ball)]
    simp only [Real.volume_real_ball hr.le,Finset.sum_const,nsmul_eq_mul]
  have hmeasure := measureReal_mono (μ:=volume) hunion
  rw [hmass,Real.volume_real_ball (by linarith : 0≤R+r)] at hmeasure
  refine ⟨J,hcentres,hcovered,hdisjoint,?_⟩
  nlinarith

#print axioms exists_finite_real_cover_with_packing_bound

end Cantor.InverseSpectral.DirectCauchy
