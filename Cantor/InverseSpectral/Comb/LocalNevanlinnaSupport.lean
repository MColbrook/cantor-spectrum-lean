module

public import Cantor.InverseSpectral.Comb.LocalBoundaryOrder
public import Cantor.InverseSpectral.Comb.PickBoundaryMonotone

/-! # Actual Nevanlinna support from local exterior limits

The genuine full upper-half-plane limits give a continuous local
`extendFrom` extension. Canonical Stieltjes--Perron vanishing on each
interior compact rectangle therefore annihilates the exterior measure.
No globally continuous inverse, boundary injectivity, or measure-support
premise is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem nevanlinna_Icc_zero_of_local_real_limits {F : ℂ → ℂ} {B : ℝ → ℝ}
    {rho : Measure ℝ} [IsFiniteMeasure rho] {beta alpha p q a b : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hrep : ∀z∈upperHalfPlaneSet,
      F z = (beta:ℂ)*z+∫t,nevanlinnaKernel z t ∂rho+(alpha:ℂ))
    (hlim : ∀x∈Ioo p q,Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ)))
    (hab : a < b) (hsub : Icc a b ⊆ Ioo p q) : rho (Icc a b) = 0 := by
  let E : ℂ → ℂ := extendFrom upperHalfPlaneSet F
  have hEF : EqOn E F upperHalfPlaneSet :=
    fun z hz => extendFrom_extends hFd.continuousOn z hz
  have hEc := continuousOn_local_upper_extension hFd hlim
  have hcont : ContinuousOn (fun z => (E z).im) (Icc a b ×ℂ Icc (0:ℝ) 1) := by
    apply (hEc.mono ?_).im
    intro z hz
    exact ⟨hz.2.1,hsub hz.1⟩
  have hzero (x : ℝ) (hx : x ∈ Icc a b) : (E (x:ℂ)).im = 0 := by
    have heq : E (x:ℂ) = (B x:ℂ) := by
      apply extendFrom_eq _ (hlim x (hsub hx))
      rw [Complex.closure_setOfPred_lt_im]
      simp
    rw [heq]
    exact Complex.ofReal_im _
  apply measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add
    (F:=E) (beta:=beta) (c:=alpha) _ hab zero_lt_one hcont hzero
  intro z hz
  rw [hEF hz]
  exact hrep z hz

theorem nevanlinna_support_of_real_exterior_limits {F : ℂ → ℂ} {B : ℝ → ℝ}
    {rho : Measure ℝ} [IsFiniteMeasure rho] {beta alpha X : ℝ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hrep : ∀z∈upperHalfPlaneSet,
      F z = (beta:ℂ)*z+∫t,nevanlinnaKernel z t ∂rho+(alpha:ℂ))
    (hlim : ∀x : ℝ,x < 0 ∨ X < x →
      Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ))) :
    rho.support ⊆ Icc (0:ℝ) X := by
  intro x hx
  by_contra hn
  have hpos := (Measure.mem_support_iff_forall x).mp hx
  by_cases hright : X < x
  · let a : ℝ := (X+x)/2
    let b : ℝ := x+1
    have hab : a < b := by dsimp [a,b];linarith
    have hsub : Icc a b ⊆ Ioo X (x+2) := by
      intro t ht
      dsimp [a,b] at ht
      constructor <;> linarith [ht.1,ht.2]
    have hnull := nevanlinna_Icc_zero_of_local_real_limits hFd hrep
      (fun t ht => hlim t (Or.inr ht.1)) hab hsub
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds
      (by dsimp [a];linarith) (by dsimp [b];linarith)
    exact (hpos _ hnhds).ne' hnull
  · have hleft : x < 0 := by
      by_contra hl
      exact hn ⟨le_of_not_gt hl,le_of_not_gt hright⟩
    let a : ℝ := x-1
    let b : ℝ := x/2
    have hab : a < b := by dsimp [a,b];linarith
    have hsub : Icc a b ⊆ Ioo (x-2) (0:ℝ) := by
      intro t ht
      dsimp [a,b] at ht
      constructor <;> linarith [ht.1,ht.2]
    have hnull := nevanlinna_Icc_zero_of_local_real_limits hFd hrep
      (fun t ht => hlim t (Or.inl ht.2)) hab hsub
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds
      (by dsimp [a];linarith) (by dsimp [b];linarith)
    exact (hpos _ hnhds).ne' hnull

#print axioms nevanlinna_Icc_zero_of_local_real_limits
#print axioms nevanlinna_support_of_real_exterior_limits

end Cantor.InverseSpectral.Comb
