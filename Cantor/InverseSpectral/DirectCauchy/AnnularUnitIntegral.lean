module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCoverIntegral
public import Cantor.InverseSpectral.DirectCauchy.RelativeA1AllRadii
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.RestrictedRatioDomination

/-! # Actual annular integral control through every bounded carrier scale

The annular cover is constructed. Every local denominator is proved
positive using the integrated relative A1 inequality and the positive
outer mass. Actual restricted-measure domination then bounds each ball
integral, and the proved finite-cover estimate assembles them.
This proof reuses the author's checked AnnularIntegralBound construction
with the proved all-radii carrier A1 bound. The radius in the explicit
constant cancels against the cover radius;
no analytic covering or kernel-density bound is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set

theorem annular_unit_carrier_integral_bound {K : Set ℝ} (hK : IsCompact K) (hK01 : K⊆Icc 0 1) (h0 : 0∈K)
    {w : ℝ→ℝ} (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0)
    {A kappa B : ℝ} (hA : 0<A) (hk : 0<kappa) (hB : 0≤B)
    (hA1 : HasRelativeA1Bound K w A)
    (hden : ∀a∈K,∀r : ℝ,0<r → r≤1 → kappa*r≤volume.real (K∩ball a r))
    (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=nu)
    (mu : ℂ→Measure ℝ) (hmu : ∀p,IsProbabilityMeasure (mu p))
    (hratio : ∀a r : ℝ,0<r → ∀p : ℂ,4*r≤‖p-(a:ℂ)‖ →
      ∀F G : Set ℝ,MeasurableSet F → F⊆ball a r → MeasurableSet G → G⊆ball a r →
        (mu p).real F*nu.real G≤B*nu.real F*(mu p).real G)
    {c R M : ℝ} (hc : c∈K) (hR : 0<R) (hR1 : R≤2) (hM : 1≤M)
    (houter : 0<nu.real (ball c (2*R)))
    {g : ℝ→ℝ} (hgn : Integrable g nu) (hg0 : ∀t,0≤g t)
    (hgs : ∀t∉annularCarrier K c R M,g t=0)
    {p : ℂ} (hp : ‖p-(c:ℂ)‖≤R/(2*M)) (hgm : Integrable g (mu p)) :
    (∫t,g t∂mu p)≤
      ((100*M+1)*(4*A*R*B/(kappa*(3*annularCoverRadius R M))))/
        nu.real (ball c (2*R))*(∫t,g t∂nu) := by
  letI : IsProbabilityMeasure (mu p) := hmu p
  have hM0 : 0<M := zero_lt_one.trans_le hM
  let r : ℝ := 3*annularCoverRadius R M
  have hr : 0<r := mul_pos (by norm_num) (div_pos hR (mul_pos (by norm_num) hM0))
  have hrR : r<R/2 := by
    change 3*(R/(100*M))<R/2
    rw [←mul_div_assoc,div_lt_iff₀ (mul_pos (by norm_num) hM0)]
    nlinarith [mul_le_mul_of_nonneg_left hM hR.le]
  obtain ⟨J,hcentres,hcover,hcard,hinside,hfar⟩ := exists_actual_annular_carrier_cover hK hR hM
  let C0 : ℝ := 4*A*R*B/(kappa*r)
  let C : ℝ := C0/nu.real (ball c (2*R))
  have hC00 : 0≤C0 := div_nonneg (by positivity) (mul_pos hk hr).le
  have hC0 : 0≤C := div_nonneg hC00 houter.le
  have hlocal (a : ℝ) (ha : a∈J) : (∫t in ball a r,g t∂mu p)≤C*(∫t,g t∂nu) := by
    have haK : a∈K := (hcentres a ha).1
    have hmass := relativeA1_unit_weighted_carrier_mass_comparison hK.isClosed hK01 h0 hwm hw hw0 hzero hA.le hA1
      hc (by positivity : 0<2*R) (hinside a ha)
      (hden a haK r hr (hrR.le.trans (by linarith : R/2≤1)))
    rw [hrepr] at hmass
    have hsmall : 0<nu.real (ball a r) := by
      by_contra hn
      have hnonpos := le_of_not_gt hn
      have hleft : 0<kappa*r*nu.real (ball c (2*R)) := mul_pos (mul_pos hk hr) houter
      have hright : (2*A*(2*R))*nu.real (ball a r)≤0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
      linarith
    have hcoef : B/nu.real (ball a r)≤C := by
      apply (div_le_div_iff₀ hsmall houter).2
      have heq : C0*(kappa*r)=4*A*R*B := div_mul_cancel₀ _ (mul_ne_zero hk.ne' hr.ne')
      apply (mul_le_mul_iff_left₀ (mul_pos hk hr)).mp
      calc
        (B*nu.real (ball c (2*R)))*(kappa*r)=B*(kappa*r*nu.real (ball c (2*R))) := by ring
        _≤B*((2*A*(2*R))*nu.real (ball a r)) := mul_le_mul_of_nonneg_left hmass hB
        _=(4*A*R*B)*nu.real (ball a r) := by ring
        _=(C0*nu.real (ball a r))*(kappa*r) := by rw [←heq];ring
    have hgi : Integrable ((ball a r).indicator g) nu := hgn.indicator measurableSet_ball
    have htest := integral_le_of_supported_local_set_ratio measurableSet_ball hB hsmall
      (fun F hF hFs => hratio a r hr p (hfar p hp a ha) F (ball a r) hF hFs measurableSet_ball subset_rfl)
      hgi (fun t => indicator_nonneg (fun _ _ => hg0 _) _)
      (fun t ht => indicator_of_notMem ht g)
    rw [integral_indicator measurableSet_ball] at htest
    have hind : (∫t,(ball a r).indicator g t∂nu)≤∫t,g t∂nu :=
      integral_mono hgi hgn (fun t => by
        by_cases ht : t∈ball a r
        · simp only [indicator_of_mem ht,le_refl]
        · simpa only [indicator_of_notMem ht] using! hg0 t)
    exact htest.trans ((mul_le_mul_of_nonneg_left hind (div_nonneg hB hsmall.le)).trans
      (mul_le_mul_of_nonneg_right hcoef (integral_nonneg hg0)))
  have hbound := integral_le_card_mul_of_finite_ball_cover hgm hgn hg0 hgs J r C hcover hlocal
  have hlast : (J.card:ℝ)*C*(∫t,g t∂nu)≤(100*M+1)*C*(∫t,g t∂nu) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC0) (integral_nonneg hg0)
  calc
    (∫t,g t∂mu p)≤(J.card:ℝ)*C*(∫t,g t∂nu) := hbound
    _≤(100*M+1)*C*(∫t,g t∂nu) := hlast
    _=((100*M+1)*(4*A*R*B/(kappa*(3*annularCoverRadius R M))))/
        nu.real (ball c (2*R))*(∫t,g t∂nu) := by dsimp only [C,C0,r];ring

#print axioms annular_unit_carrier_integral_bound

end Cantor.InverseSpectral.DirectCauchy
