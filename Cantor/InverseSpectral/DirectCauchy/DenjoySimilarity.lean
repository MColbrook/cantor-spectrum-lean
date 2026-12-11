module

public import Cantor.InverseSpectral.DirectCauchy.PositiveCarrierBarrier
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-! # Literal similarities and their real carriers

All carrier, centre, scale and reflection identities refer to the actual
affine map. Positive harmonic zero-carrier potentials pull back through
this map, thereby constructing actual barriers for the scaled carrier.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

def denjoySimilarity (c R : ℝ) (z : ℂ) : ℂ := (c : ℂ)+R • z

def denjoyScaledCarrier (K : Set ℝ) (c R : ℝ) : Set ℝ := (fun t : ℝ => c+R*t) ⁻¹' K

theorem continuous_denjoySimilarity (c R : ℝ) : Continuous (denjoySimilarity c R) :=
  continuous_const.add (continuous_id.const_smul R)

theorem isClosed_denjoyScaledCarrier {K : Set ℝ} (hK : IsClosed K) (c R : ℝ) :
    IsClosed (denjoyScaledCarrier K c R) :=
  hK.preimage (continuous_const.add (continuous_const.mul continuous_id))

theorem denjoySimilarity_mem_carrier_iff {K : Set ℝ} (c : ℝ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    denjoySimilarity c R z ∈ realCarrier K ↔ z ∈ realCarrier (denjoyScaledCarrier K c R) := by
  change ((c : ℂ)+R • z).im=0 ∧ ((c : ℂ)+R • z).re ∈ K ↔ z.im=0 ∧ c+R*z.re ∈ K
  simp only [Complex.add_im,Complex.ofReal_im,Complex.smul_im,zero_add,
    Complex.add_re,Complex.ofReal_re,Complex.smul_re,smul_eq_mul,mul_eq_zero,hR.ne',false_or]

theorem denjoySimilarity_conj (c R : ℝ) (z : ℂ) :
    denjoySimilarity c R (conj z)=conj (denjoySimilarity c R z) := by simp [denjoySimilarity]

theorem denjoySimilarity_maps_closedBall (c : ℝ) {R : ℝ} (hR : 0 < R)
    (r : ℝ) : MapsTo (denjoySimilarity c R) (closedBall 0 r) (closedBall (c : ℂ) (R*r)) := by
  intro z hz
  change dist ((c : ℂ)+R • z) (c : ℂ) ≤ R*r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hR.le

theorem denjoySimilarity_maps_ball (c : ℝ) {R : ℝ} (hR : 0 < R)
    (r : ℝ) : MapsTo (denjoySimilarity c R) (ball 0 r) (ball (c : ℂ) (R*r)) := by
  intro z hz
  change dist ((c : ℂ)+R • z) (c : ℂ) < R*r
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR

theorem scaled_carrier_barriers_of_positive_harmonic {K : Set ℝ} (hK : IsClosed K)
    {g : ℂ → ℝ} (hc : Continuous g) (hh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hpos : ∀z ∈ (realCarrier K)ᶜ, 0 < g z) (hzero : ∀z ∈ realCarrier K, g z=0)
    (c : ℝ) {R : ℝ} (hR : 0 < R) (a : ℂ) (r : ℝ) :
    ∀ξ ∈ frontier (ball a r \ realCarrier (denjoyScaledCarrier K c R)), ∃w : ℂ → ℝ,
      IsBarrier (ball a r \ realCarrier (denjoyScaledCarrier K c R)) ξ w := by
  let g' : ℂ → ℝ := g ∘ denjoySimilarity c R
  have hg'c : Continuous g' := hc.comp (continuous_denjoySimilarity c R)
  have hg'h : HarmonicOnNhd g' (realCarrier (denjoyScaledCarrier K c R))ᶜ := by
    intro z hz
    exact (harmonicAt_comp_const_add_smul_iff (c : ℂ) hR.ne').mpr
      (hh _ (fun h => hz ((denjoySimilarity_mem_carrier_iff c hR z).mp h)))
  have hg'p : ∀z ∈ (realCarrier (denjoyScaledCarrier K c R))ᶜ, 0 < g' z :=
    fun z hz => hpos _ (fun h => hz ((denjoySimilarity_mem_carrier_iff c hR z).mp h))
  have hg'z : ∀z ∈ realCarrier (denjoyScaledCarrier K c R), g' z=0 :=
    fun z hz => hzero _ ((denjoySimilarity_mem_carrier_iff c hR z).mpr hz)
  exact ball_carrier_barriers_of_positive_harmonic (isClosed_denjoyScaledCarrier hK c R)
    hg'c hg'h hg'p hg'z a r

#print axioms continuous_denjoySimilarity
#print axioms isClosed_denjoyScaledCarrier
#print axioms denjoySimilarity_mem_carrier_iff
#print axioms denjoySimilarity_conj
#print axioms denjoySimilarity_maps_closedBall
#print axioms denjoySimilarity_maps_ball
#print axioms scaled_carrier_barriers_of_positive_harmonic

end Cantor.InverseSpectral.DirectCauchy
