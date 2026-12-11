module

public import Cantor.InverseSpectral.DirectCauchy.DenjoySimilarity
public import Cantor.InverseSpectral.DirectCauchy.DenjoyBoundaryHarnack

/-! # The genuine boundary Harnack ratio at every real centre and scale

The local function data contain only the literal harmonicity, continuity,
sign, zero-carrier and reflection conditions. A genuine positive harmonic
zero-carrier potential supplies actual barriers after every similarity.
Thus no regularity or comparison field is added to the local function data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

structure IsLocalDenjoyFunction (K : Set ℝ) (c r : ℝ) (u : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd u (ball (c : ℂ) r \ realCarrier K)
  continuous : ContinuousOn u (closedBall (c : ℂ) r)
  nonnegative : ∀z ∈ closedBall (c : ℂ) r, 0 ≤ u z
  zero_carrier : ∀z ∈ ball (c : ℂ) r ∩ realCarrier K, u z=0
  symmetric : ∀z ∈ closedBall (c : ℂ) r, u (conj z)=u z

theorem IsLocalDenjoyFunction.pullback {K : Set ℝ} {c R r : ℝ} (hR : 0 < R)
    {u : ℂ → ℝ} (hu : IsLocalDenjoyFunction K c (R*r) u) :
    IsLocalDenjoyFunction (denjoyScaledCarrier K c R) 0 r (u ∘ denjoySimilarity c R) := by
  have hclosed := denjoySimilarity_maps_closedBall c hR r
  have hopen := denjoySimilarity_maps_ball c hR r
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) r := by simpa only [Complex.ofReal_zero] using hz.1
    exact (harmonicAt_comp_const_add_smul_iff (c : ℂ) hR.ne').mpr
      (hu.harmonic _ ⟨hopen hz',fun hc => hz.2 ((denjoySimilarity_mem_carrier_iff c hR z).mp hc)⟩)
  · simpa only [Complex.ofReal_zero] using
      hu.continuous.comp (continuous_denjoySimilarity c R).continuousOn hclosed
  · intro z hz
    exact hu.nonnegative _ (hclosed (by simpa only [Complex.ofReal_zero] using hz))
  · intro z hz
    exact hu.zero_carrier _ ⟨hopen (by simpa only [Complex.ofReal_zero] using hz.1),
      (denjoySimilarity_mem_carrier_iff c hR z).mpr hz.2⟩
  · intro z hz
    change u (denjoySimilarity c R (conj z))=u (denjoySimilarity c R z)
    rw [denjoySimilarity_conj]
    exact hu.symmetric _ (hclosed (by simpa only [Complex.ofReal_zero] using hz))

theorem denjoySimilarity_pullback_small_point (c : ℝ) {R : ℝ} (hR : 0 < R)
    {p : ℂ} (hp : p ∈ closedBall (c : ℂ) (R/8)) :
    ∃w ∈ closedBall (0 : ℂ) (1/8), denjoySimilarity c R w=p := by
  let w : ℂ := R⁻¹ • (p-(c : ℂ))
  refine ⟨w,?_,?_⟩
  · rw [mem_closedBall_zero_iff]
    change ‖R⁻¹ • (p-(c : ℂ))‖ ≤ 1/8
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hp' : ‖p-(c : ℂ)‖ ≤ R/8 := by simpa only [mem_closedBall,dist_eq_norm] using hp
    exact (mul_le_mul_of_nonneg_left hp' (inv_nonneg.mpr hR.le)).trans_eq (by field_simp)
  · dsimp only [denjoySimilarity,w]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul,add_sub_cancel]

theorem exists_uniform_scaled_denjoy_boundary_harnack :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀c R : ℝ, 0 < R → ∀u v : ℂ → ℝ,
        IsLocalDenjoyFunction K c (R*32) u → IsLocalDenjoyFunction K c (R*32) v →
        ∀p ∈ closedBall (c : ℂ) (R/8),
          u p*v (denjoySimilarity c R (2*I)) ≤ C*u (denjoySimilarity c R (2*I))*v p := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_denjoy_boundary_harnack
  refine ⟨C,hC,?_⟩
  intro K hK g hgc hgh hgp hgz c R hR u v hu hv p hp
  have hK' := isClosed_denjoyScaledCarrier hK c R
  have hreg := scaled_carrier_barriers_of_positive_harmonic hK hgc hgh hgp hgz c hR 0 8
  have hfu := hu.pullback hR
  have hfv := hv.pullback hR
  obtain ⟨w,hw,hTw⟩ := denjoySimilarity_pullback_small_point c hR hp
  have h := hbound (denjoyScaledCarrier K c R) hK' hreg
    (u ∘ denjoySimilarity c R) (v ∘ denjoySimilarity c R)
    (by simpa only [Complex.ofReal_zero] using hfu.harmonic)
    (by simpa only [Complex.ofReal_zero] using hfu.continuous)
    (by simpa only [Complex.ofReal_zero] using hfu.nonnegative)
    (by simpa only [Complex.ofReal_zero] using hfu.zero_carrier)
    (by simpa only [Complex.ofReal_zero] using hfu.symmetric)
    (by simpa only [Complex.ofReal_zero] using hfv.harmonic)
    (by simpa only [Complex.ofReal_zero] using hfv.continuous)
    (by simpa only [Complex.ofReal_zero] using hfv.nonnegative)
    (by simpa only [Complex.ofReal_zero] using hfv.zero_carrier)
    (by simpa only [Complex.ofReal_zero] using hfv.symmetric) w hw
  simpa only [Function.comp_apply,hTw] using h

#print axioms IsLocalDenjoyFunction.pullback
#print axioms denjoySimilarity_pullback_small_point
#print axioms exists_uniform_scaled_denjoy_boundary_harnack

end Cantor.InverseSpectral.DirectCauchy
