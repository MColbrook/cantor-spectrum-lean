module

public import Cantor.InverseSpectral.InfiniteAbel.GapCircleContribution

/-! # Exact half-period winding on the actual divisor circle

The integer in the additive Green period is retained before division by
two. After subtraction of the all-lower-endpoint origin, the resulting
class is exactly the literal signed Abel gap contribution. Both
semicircles and their identified endpoints are included.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology

def realDivisorSheetSign (theta : Real.Angle) : ℝ := if 0≤theta.sin then 1 else -1

def gapHalfCirclePeriod (a b : ℝ) (omega : ℝ→ℝ) (r : ℝ) (theta : Real.Angle) : ℝ :=
  let x := gapNode a b theta
  let q : ℝ := if x<r then 1 else 0
  (q+realDivisorSheetSign theta*(omega x+q-1))/2

theorem sin_nonneg_iff_le_pi_of_mem_period {t : ℝ} (ht : t∈Ico 0 (2*Real.pi)) :
    0≤Real.sin t ↔ t≤Real.pi := by
  constructor
  · intro hs
    by_contra hn
    have hs' := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2] : 0<2*Real.pi-t)
      (by linarith : 2*Real.pi-t<Real.pi)
    rw [Real.sin_two_pi_sub] at hs'
    linarith
  · exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1

theorem gapHalfCirclePeriod_coe_eq_contribution {a b r t : ℝ} {omega : ℝ→ℝ} {m n : ℤ}
    (ht : t∈Ico 0 (2*Real.pi)) (hleft : omega a=(m : ℝ)) :
    ((gapHalfCirclePeriod a b omega r (t : Real.Angle)-(1-omega a)/2 : ℝ) : AddCircle (1 : ℝ))=
      gapCircleContribution a b omega n (t : Real.Angle) := by
  rw [gapCircleContribution_coe ht]
  apply sub_eq_zero.mp
  rw [←AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  have hnode : gapNode a b (t : Real.Angle)=realGapNode a b t := by
    simp only [gapNode,realGapNode,Real.Angle.cos_coe]
  by_cases h : t≤Real.pi
  · have hs : 0≤Real.sin t := (sin_nonneg_iff_le_pi_of_mem_period ht).mpr h
    by_cases hq : realGapNode a b t<r
    · refine ⟨m,?_⟩
      simp [gapHalfCirclePeriod,realDivisorSheetSign,Real.Angle.sin_coe,hs,hnode,
        hq,normalizedGapPath,h,hleft,zsmul_eq_mul]
      ring
    · refine ⟨m-1,?_⟩
      simp [gapHalfCirclePeriod,realDivisorSheetSign,Real.Angle.sin_coe,hs,hnode,
        hq,normalizedGapPath,h,hleft,zsmul_eq_mul]
      ring
  · have hs : ¬0≤Real.sin t := by
      intro hs
      exact h ((sin_nonneg_iff_le_pi_of_mem_period ht).mp hs)
    refine ⟨-n,?_⟩
    simp [gapHalfCirclePeriod,realDivisorSheetSign,Real.Angle.sin_coe,hs,hnode,
      normalizedGapPath,h,hleft,zsmul_eq_mul]
    split_ifs <;> ring

theorem gapHalfCirclePeriod_eq_contribution {a b r : ℝ} {omega : ℝ→ℝ} {m n : ℤ}
    (hleft : omega a=(m : ℝ)) (theta : Real.Angle) :
    ((gapHalfCirclePeriod a b omega r theta-(1-omega a)/2 : ℝ) : AddCircle (1 : ℝ))=
      gapCircleContribution a b omega n theta := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  let t := AddCircle.equivIco (2*Real.pi) 0 theta
  have ht : (t : ℝ)∈Ico 0 (2*Real.pi) := by simpa only [zero_add] using t.property
  have htheta : ((t : ℝ) : Real.Angle)=theta := AddCircle.coe_equivIco
  rw [←htheta]
  exact gapHalfCirclePeriod_coe_eq_contribution ht hleft

#print axioms sin_nonneg_iff_le_pi_of_mem_period
#print axioms gapHalfCirclePeriod_coe_eq_contribution
#print axioms gapHalfCirclePeriod_eq_contribution

end Cantor.InverseSpectral.InfiniteAbel
