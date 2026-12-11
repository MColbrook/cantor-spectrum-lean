module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass

/-! # The actual nontangential Denjoy Hardy differential interface

Every fixed positive cone aperture is included in each one-sided trace
condition. This records the nontangential trace convention in the
primary Zinsmeister (1989), pp. 364--365, Corollary 1(6), unlike the
stronger full-half-plane limits in DenjoyClass. The proved implication
below goes from full traces to nontangential traces only.

These are actual function-space interfaces and an elementary inclusion;
no direct Cauchy identity or divisor-product membership is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Set
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def upperNontangentialCone (x aperture : ℝ) : Set ℂ :=
  {z : ℂ|0<z.im ∧ |z.re-x|≤aperture*z.im}

def lowerNontangentialCone (x aperture : ℝ) : Set ℂ :=
  {z : ℂ|z.im<0 ∧ |z.re-x|≤aperture*(-z.im)}

def HasUpperNontangentialTrace (F : ℂ→ℂ) (x : ℝ) (a : ℂ) : Prop :=
  ∀aperture : ℝ,0<aperture →
    Tendsto F (𝓝[upperNontangentialCone x aperture] (x:ℂ)) (𝓝 a)

def HasLowerNontangentialTrace (F : ℂ→ℂ) (x : ℝ) (a : ℂ) : Prop :=
  ∀aperture : ℝ,0<aperture →
    Tendsto F (𝓝[lowerNontangentialCone x aperture] (x:ℂ)) (𝓝 a)

structure NontangentialDenjoyHardyDifferential (K : Set ℝ) (F : ℂ→ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F (realCarrier K)ᶜ
  zeroAtInfinity : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)
  powerMajorant : HasPowerHarmonicMajorant K F
  integrableTraces : ∃plus minus : ℝ→ℂ,
    IntegrableOn plus K ∧ IntegrableOn minus K ∧
    (∀ᵐx∂volume.restrict K,HasUpperNontangentialTrace F x (plus x)) ∧
    (∀ᵐx∂volume.restrict K,HasLowerNontangentialTrace F x (minus x))

theorem hasUpperNontangentialTrace_of_full {F : ℂ→ℂ} {x : ℝ} {a : ℂ}
    (h : Tendsto F (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x:ℂ)) (𝓝 a)) :
    HasUpperNontangentialTrace F x a := by
  intro aperture haperture
  exact h.mono_left (nhdsWithin_mono _ (fun z hz => hz.1))

theorem hasLowerNontangentialTrace_of_full {F : ℂ→ℂ} {x : ℝ} {a : ℂ}
    (h : Tendsto F (𝓝[{z : ℂ|z.im<0}] (x:ℂ)) (𝓝 a)) :
    HasLowerNontangentialTrace F x a := by
  intro aperture haperture
  exact h.mono_left (nhdsWithin_mono _ (fun z hz => hz.1))

theorem DenjoyHardyDifferential.toNontangential {K : Set ℝ} {F : ℂ→ℂ}
    (hF : DenjoyHardyDifferential K F) : NontangentialDenjoyHardyDifferential K F := by
  obtain ⟨plus,minus,hp,hm,hpt,hmt⟩ := hF.integrableTraces
  refine ⟨hF.holomorphic,hF.zeroAtInfinity,hF.powerMajorant,plus,minus,hp,hm,?_,?_⟩
  · filter_upwards [hpt] with x hx
    exact hasUpperNontangentialTrace_of_full hx
  · filter_upwards [hmt] with x hx
    exact hasLowerNontangentialTrace_of_full hx

#print axioms hasUpperNontangentialTrace_of_full
#print axioms hasLowerNontangentialTrace_of_full
#print axioms DenjoyHardyDifferential.toNontangential

end Cantor.InverseSpectral.DirectCauchy
