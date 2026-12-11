module

public import Cantor.InverseSpectral.HomogeneousPW.PerronDomainMonotone

/-! # Continuous subharmonic pasting at a circular interface

The positive part is zero on the interface. Outside the ball its zero
extension touches the harmonic constant zero from above, which proves
the required local mean inequality there as well as on the circle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set Metric TauCeti InnerProductSpace

theorem continuous_positiveBallExtension {v : ℂ→ℝ} {R : ℝ} (hR : 0<R)
    (hvc : ContinuousOn (fun z=>max (v z) 0) (closedBall (0:ℂ) R))
    (hzero : ∀z∈sphere (0:ℂ) R,max (v z) 0=0) :
    Continuous (positiveBallExtension v R) := by
  classical
  rw [←continuousOn_univ]
  apply ContinuousOn.piecewise
  · intro z hz
    apply hzero
    simpa only [frontier_ball _ hR.ne'] using hz.2
  · apply hvc.mono
    intro z hz
    simpa only [closure_ball (0:ℂ) hR.ne'] using hz.2
  · exact continuousOn_const

theorem subharmonicOn_positiveBallExtension {v : ℂ→ℝ} {R : ℝ} (hR : 0<R)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hv : SubharmonicOn v (Ω∩ball (0:ℂ) R))
    (hvc : ContinuousOn (fun z=>max (v z) 0) (closedBall (0:ℂ) R))
    (hzero : ∀z∈sphere (0:ℂ) R,max (v z) 0=0) :
    SubharmonicOn (positiveBallExtension v R) Ω := by
  classical
  have hwc:=continuous_positiveBallExtension hR hvc hzero
  refine ⟨hwc.continuousOn,?_⟩
  intro z hz
  by_cases hzR : z∈ball (0:ℂ) R
  · have hh : SubharmonicOn (positiveBallExtension v R) (Ω∩ball (0:ℂ) R) :=
      (hv.sup (harmonicOnNhd_const 0).subharmonicOn (hΩ.inter isOpen_ball)).congr
        (hΩ.inter isOpen_ball) (fun w hw=>by simp only [positiveBallExtension,Set.piecewise,if_pos hw.2,Pi.sup_apply])
    exact hh.frequently_le_setAverage z ⟨hz,hzR⟩
  · apply (harmonicOnNhd_const 0).subharmonicOn.frequently_le_setAverage_of_le
      hΩ hwc.continuousOn (fun w _=>positiveBallExtension_nonneg v R w) hz
    simp only [positiveBallExtension,Set.piecewise,if_neg hzR]

#print axioms continuous_positiveBallExtension
#print axioms subharmonicOn_positiveBallExtension

end Cantor.InverseSpectral.HomogeneousPW
