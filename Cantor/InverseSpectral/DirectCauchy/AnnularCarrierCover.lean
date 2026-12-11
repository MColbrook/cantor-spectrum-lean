module

public import Cantor.InverseSpectral.DirectCauchy.FiniteRealCover

/-! # Constructed annular carrier covers uniformly far from the inner disk

The actual finite Vitali cover has at most 100M+1 selected centres.
Every selected triple ball lies in the doubled outer interval, and
every point of the inner planar disk is at least four triple radii
away from its centre. These are the literal geometric inputs of the
proved local harmonic-measure comparison, without a covering premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set

def annularCarrier (K : Set ℝ) (c R M : ℝ) : Set ℝ :=
  K∩{t : ℝ|R/M≤|t-c| ∧ |t-c|≤R}

def annularCoverRadius (R M : ℝ) : ℝ := R/(100*M)

theorem exists_actual_annular_carrier_cover {K : Set ℝ} (hK : IsCompact K)
    {c R M : ℝ} (hR : 0<R) (hM : 1≤M) :
    ∃J : Finset ℝ,(∀a∈J,a∈annularCarrier K c R M) ∧
      annularCarrier K c R M⊆⋃a∈J,ball a (3*annularCoverRadius R M) ∧
      (J.card:ℝ)≤100*M+1 ∧
      (∀a∈J,ball a (3*annularCoverRadius R M)⊆ball c (2*R)) ∧
      ∀z : ℂ,‖z-(c:ℂ)‖≤R/(2*M) → ∀a∈J,
        4*(3*annularCoverRadius R M)≤‖z-(a:ℂ)‖ := by
  have hM0 : 0<M := zero_lt_one.trans_le hM
  let r : ℝ := annularCoverRadius R M
  have hr : 0<r := div_pos hR (mul_pos (by norm_num) hM0)
  have hclosed : IsClosed {t : ℝ|R/M≤|t-c| ∧ |t-c|≤R} :=
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)).inter
      (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const)
  have hS : IsCompact (annularCarrier K c R M) := hK.inter_right hclosed
  have hsub : annularCarrier K c R M⊆Icc (c-R) (c+R) := by
    intro t ht
    have h := abs_le.mp ht.2.2
    constructor <;> linarith
  obtain ⟨J,hcentres,hcover,hdisjoint,hcard⟩ :=
    exists_finite_real_cover_with_packing_bound hS hsub hR.le hr
  have hrid : (100*M)*r=R := by
    dsimp only [r,annularCoverRadius]
    field_simp [hM0.ne']
  have hcard' : (J.card:ℝ)≤100*M+1 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith [hcard,hrid]
  have hrR : 3*r<R := by
    change 3*(R/(100*M))<R
    rw [←mul_div_assoc,div_lt_iff₀ (mul_pos (by norm_num) hM0)]
    nlinarith [mul_le_mul_of_nonneg_left hM hR.le]
  have hfractions : 12*r+R/(2*M)≤R/M := by
    have h1 : r=(R/M)/100 := by dsimp only [r,annularCoverRadius];field_simp [hM0.ne'] <;> ring
    have h2 : R/(2*M)=(R/M)/2 := by field_simp [hM0.ne'] <;> ring
    rw [h1,h2]
    nlinarith [div_nonneg hR.le hM0.le]
  refine ⟨J,hcentres,hcover,hcard',?_,?_⟩
  · intro a ha t ht
    have hac : dist a c≤R := by
      rw [Real.dist_eq]
      exact (hcentres a ha).2.2
    apply mem_ball.mpr
    have h := dist_triangle t a c
    have hta := mem_ball.mp ht
    linarith
  · intro z hz a ha
    have hac : R/M≤‖(a:ℂ)-(c:ℂ)‖ := by
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (hcentres a ha).2.1
    have htriangle := dist_triangle (a:ℂ) z (c:ℂ)
    simp only [dist_eq_norm,norm_sub_rev (a:ℂ) z] at htriangle
    linarith

#print axioms exists_actual_annular_carrier_cover

end Cantor.InverseSpectral.DirectCauchy
