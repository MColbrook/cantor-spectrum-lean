module

public import Cantor.InverseSpectral.DirectCauchy.AnnularIntegralBound
public import Cantor.InverseSpectral.DirectCauchy.FiniteRealCover

/-! # Actual near-ball integral control

The genuine finite Vitali cover of K intersect closedBall(c,16*y)
uses radius y/100 and at most 1601 centres. Real centres are always at
distance at least y from c+i*y, so every triple ball satisfies the proved
far-point local ratio. Actual relative A1 then gives the denominator
bound, with the same argument as the attributed annular estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set

theorem near_local_ratio_integral_bound {K : Set ℝ} (hK : IsCompact K)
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
    {c y : ℝ} (hc : c∈K) (hy : 0<y) (hy1 : y≤1/64)
    (houter : 0<nu.real (ball c (32*y)))
    {g : ℝ→ℝ} (hgn : Integrable g nu) (hg0 : ∀t,0≤g t)
    (hgs : ∀t∉K∩closedBall c (16*y),g t=0)
    (hgm : Integrable g (mu ((c:ℂ)+(y:ℂ)*I))) :
    (∫t,g t∂mu ((c:ℂ)+(y:ℂ)*I))≤
      (1601*(6400*A*B/(3*kappa)))/nu.real (ball c (32*y))*(∫t,g t∂nu) := by
  let p : ℂ := (c:ℂ)+(y:ℂ)*I
  letI : IsProbabilityMeasure (mu p) := hmu p
  let S : Set ℝ := K∩closedBall c (16*y)
  let r0 : ℝ := y/100
  let r : ℝ := 3*r0
  have hr0 : 0<r0 := by dsimp only [r0];positivity
  have hr : 0<r := by dsimp only [r];positivity
  have hr1 : r≤1 := by dsimp only [r,r0];linarith
  have hS : IsCompact S := hK.inter_right isClosed_closedBall
  have hSI : S⊆Icc (c-16*y) (c+16*y) := by
    intro a ha
    have hab : |a-c|≤16*y := by simpa only [mem_closedBall,Real.dist_eq] using ha.2
    have hb := abs_le.mp hab
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨J,hcentres,hcover,hdisjoint,hpacking⟩ :=
    exists_finite_real_cover_with_packing_bound hS hSI (by positivity : 0≤16*y) hr0
  have hcard : (J.card:ℝ)≤1601 := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hr0
    dsimp only [r0] at ht hpacking
    nlinarith
  have hinside (a : ℝ) (ha : a∈J) : ball a r⊆ball c (32*y) := by
    have haS := hcentres a ha
    intro t ht
    apply mem_ball.mpr
    have hdist : dist a c≤16*y := mem_closedBall.mp haS.2
    have htr : dist t a<r := mem_ball.mp ht
    have htri := dist_triangle t a c
    dsimp only [r,r0] at htr
    linarith
  have hfar (a : ℝ) : 4*r≤‖p-(a:ℂ)‖ := by
    have hi : (p-(a:ℂ)).im=y := by simp [p]
    have hn : y≤‖p-(a:ℂ)‖ := by
      simpa only [hi,abs_of_pos hy] using! Complex.abs_im_le_norm (p-(a:ℂ))
    dsimp only [r,r0]
    linarith
  let C0 : ℝ := 6400*A*B/(3*kappa)
  let C : ℝ := C0/nu.real (ball c (32*y))
  have hC00 : 0≤C0 := by dsimp only [C0];positivity
  have hC0 : 0≤C := div_nonneg hC00 houter.le
  have hlocal (a : ℝ) (ha : a∈J) : (∫t in ball a r,g t∂mu p)≤C*(∫t,g t∂nu) := by
    have haK : a∈K := (hcentres a ha).1
    have hmass := relativeA1_weighted_carrier_mass_comparison hK.isClosed hwm hw hw0 hzero hA.le hA1
      hc (by positivity : 0<32*y) (by linarith : 32*y≤1) (hinside a ha)
      (hden a haK r hr hr1)
    rw [hrepr] at hmass
    have hsmall : 0<nu.real (ball a r) := by
      by_contra hn
      have hnonpos := le_of_not_gt hn
      have hleft : 0<kappa*r*nu.real (ball c (32*y)) := mul_pos (mul_pos hk hr) houter
      have hright : (2*A*(32*y))*nu.real (ball a r)≤0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
      linarith
    have hcoef : B/nu.real (ball a r)≤C := by
      apply (div_le_div_iff₀ hsmall houter).2
      have heq : C0*(kappa*r)=64*A*y*B := by
        dsimp only [C0,r,r0]
        field_simp [hk.ne']
        <;> ring
      apply (mul_le_mul_iff_left₀ (mul_pos hk hr)).mp
      calc
        (B*nu.real (ball c (32*y)))*(kappa*r)=B*(kappa*r*nu.real (ball c (32*y))) := by ring
        _≤B*((2*A*(32*y))*nu.real (ball a r)) := mul_le_mul_of_nonneg_left hmass hB
        _=(64*A*y*B)*nu.real (ball a r) := by ring
        _=(C0*nu.real (ball a r))*(kappa*r) := by rw [←heq];ring
    have hgi : Integrable ((ball a r).indicator g) nu := hgn.indicator measurableSet_ball
    have htest := integral_le_of_supported_local_set_ratio measurableSet_ball hB hsmall
      (fun F hF hFs => hratio a r hr p (hfar a) F (ball a r) hF hFs measurableSet_ball subset_rfl)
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
  calc
    (∫t,g t∂mu p)≤(J.card:ℝ)*C*(∫t,g t∂nu) := hbound
    _≤1601*C*(∫t,g t∂nu) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC0) (integral_nonneg hg0)
    _=(1601*(6400*A*B/(3*kappa)))/nu.real (ball c (32*y))*(∫t,g t∂nu) := by dsimp only [C,C0];ring

#print axioms near_local_ratio_integral_bound

end Cantor.InverseSpectral.DirectCauchy
