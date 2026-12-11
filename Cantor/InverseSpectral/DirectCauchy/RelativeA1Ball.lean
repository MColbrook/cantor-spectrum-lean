module

public import Cantor.InverseSpectral.DirectCauchy.A1SquareRoot
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A genuine local relative A1 bound controls arbitrary real balls

The relative A1 condition uses actual carrier intervals and actual
integrals. For a ball meeting the carrier, a carrier centre in that ball
gives a radius-three interval containing its doubled ball. This yields
the pointwise estimate needed for Gehring without asserting that the
zero extension is an A1 weight on the real line.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology

def HasRelativeA1Bound (K : Set ℝ) (w : ℝ→ℝ) (A : ℝ) : Prop :=
  ∀a∈K,∀r : ℝ,0<r → r≤1 →
    ∀ᵐt∂(volume.restrict (K∩ball a r)),
      (∫x in K∩ball a r,w x)≤A*volume.real (K∩ball a r)*w t

theorem relativeA1_ball_point_bound {K : Set ℝ} {w : ℝ→ℝ} {A y r : ℝ}
    (hK : IsClosed K) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hr : 0<r) (hr1 : r≤1/3) (hmeet : (K∩ball y r).Nonempty) :
    ∀ᵐt∂(volume.restrict (K∩ball y (2*r))),
      (∫x in ball y r,w x)≤(6*A*r)*w t := by
  obtain ⟨a,haK,hay⟩ := hmeet
  have hr3 : 0<3*r := by positivity
  have hr31 : 3*r≤1 := by linarith
  have hballs : ball y (2*r)⊆ball a (3*r) := by
    intro x hx
    apply mem_ball.mpr
    have hxa := dist_triangle x y a
    have hxy := mem_ball.mp hx
    have hya : dist y a<r := by simpa only [dist_comm] using! mem_ball.mp hay
    linarith
  have hsmall : ball y r⊆ball a (3*r) :=
    (ball_subset_ball (by linarith : r≤2*r)).trans hballs
  have hJintegrable : IntegrableOn w (K∩ball a (3*r)) :=
    (hw.integrableOn_isCompact (isCompact_closedBall a (3*r))).mono_set
      (fun x hx => ball_subset_closedBall hx.2)
  have hindicator : K.indicator w=w := by
    funext x
    by_cases hx : x∈K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,hzero x hx]
  have hIB : (∫x in ball y r,w x)=(∫x in K∩ball y r,w x) := by
    calc
      _ = ∫x in ball y r,K.indicator w x := by rw [hindicator]
      _ = ∫x in ball y r∩K,w x := setIntegral_indicator hK.measurableSet
      _ = _ := by rw [inter_comm]
  have hIle : (∫x in ball y r,w x)≤(∫x in K∩ball a (3*r),w x) := by
    rw [hIB]
    exact setIntegral_mono_set hJintegrable (Eventually.of_forall hw0)
      (Eventually.of_forall (fun x hx => ⟨hx.1,hsmall hx.2⟩))
  have hmeasure : volume.real (K∩ball a (3*r))≤6*r := by
    have h := measureReal_mono (μ:=volume) (s₁:=K∩ball a (3*r)) (s₂:=ball a (3*r)) inter_subset_right
    rw [Real.volume_real_ball hr3.le] at h
    linarith
  have hpoint := ae_restrict_of_ae_restrict_of_subset
    (show K∩ball y (2*r)⊆K∩ball a (3*r) from fun t ht => ⟨ht.1,hballs ht.2⟩)
    (hA1 a haK (3*r) hr3 hr31)
  filter_upwards [hpoint] with t ht
  calc
    (∫x in ball y r,w x)≤A*volume.real (K∩ball a (3*r))*w t := hIle.trans ht
    _≤(6*A*r)*w t := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmeasure hA) (hw0 t)
      convert! h using 1 <;> ring

#print axioms HasRelativeA1Bound
#print axioms relativeA1_ball_point_bound

end Cantor.InverseSpectral.DirectCauchy
