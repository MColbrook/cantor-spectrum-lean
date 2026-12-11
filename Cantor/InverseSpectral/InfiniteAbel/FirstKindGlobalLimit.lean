module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindHarmonic

/-! # The finite first-kind harmonic functions have a genuine planar limit

A limit at infinity on an open set passes to a continuous extension on
its closure by an actual closed-inequality argument. Applying this to
the first-kind primitives and the even fold gives one finite whole-plane
limit. This is the boundary-at-infinity input for their Dirichlet bounds.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter Set
open scoped Topology

theorem tendsto_cobounded_closure_of_continuousOn {B : Type*} [MetricSpace B]
    {F : ℂ→B} {U : Set ℂ} {v : B} (hc : ContinuousOn F (closure U))
    (hlim : Tendsto F (cobounded ℂ⊓𝓟 U) (𝓝 v)) :
    Tendsto F (cobounded ℂ⊓𝓟 (closure U)) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hev := (Metric.tendsto_nhds.mp hlim) (epsilon/2) (by linarith)
  rw [eventually_inf_principal,Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R,_,hR⟩ := hev
  rw [eventually_inf_principal,Filter.hasBasis_cobounded_norm.eventually_iff]
  refine ⟨R+1,trivial,fun z hz hzu=>?_⟩
  change R+1≤‖z‖ at hz
  haveI : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzu
  have hnorm : Tendsto (fun w : ℂ=>‖w‖) (𝓝[U] z) (𝓝 ‖z‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠw : ℂ in 𝓝[U] z,R≤‖w‖ :=
    (hnorm.eventually_const_lt (by linarith : R<‖z‖)).mono (fun _ hw=>hw.le)
  have hbound : ∀ᶠw : ℂ in 𝓝[U] z,dist (F w) v≤epsilon/2 := by
    filter_upwards [hnear,self_mem_nhdsWithin] with w hw hwU
    exact (hR hw hwU).le
  have hF : Tendsto F (𝓝[U] z) (𝓝 (F z)) := (hc z hzu).mono subset_closure
  have hle : dist (F z) v≤epsilon/2 :=
    isClosed_Iic.mem_of_tendsto
      (hF.dist tendsto_const_nhds) hbound
  linarith

#print axioms tendsto_cobounded_closure_of_continuousOn

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_tendsto_firstKindExtension_cobounded (i : Fin N) :
    ∃C : ℂ,Tendsto (D.firstKindExtension i.val)
      (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (𝓝 C) := by
  obtain ⟨C,hC⟩ := D.exists_tendsto_firstKindPrimitive_atInfinity i
  refine ⟨C,?_⟩
  have hC' : Tendsto (D.firstKindExtension i.val)
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 C) := by
    apply hC.congr'
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
    exact (D.firstKindExtension_eq i.val hz).symm
  have hc : ContinuousOn (D.firstKindExtension i.val) (closure upperHalfPlaneSet) := by
    simpa only [Complex.closure_setOfPred_lt_im,firstKindExtension] using
      D.continuousOn_firstKindExtension i.val
  simpa only [Complex.closure_setOfPred_lt_im] using
    InfiniteAbel.tendsto_cobounded_closure_of_continuousOn hc hC'

theorem exists_tendsto_firstKindHarmonic_cobounded (i : Fin N) :
    ∃c : ℝ,Tendsto (D.firstKindHarmonic i.val) (cobounded ℂ) (𝓝 c) := by
  obtain ⟨C,hC⟩ := D.exists_tendsto_firstKindExtension_cobounded i
  have hfold : Tendsto upperFold (cobounded ℂ) (cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    have hn : (fun z : ℂ=>‖upperFold z‖)=fun z : ℂ=>‖z‖ := by
      funext z
      by_cases hz : 0≤z.im
      · rw [upperFold_of_im_nonneg hz]
      · rw [upperFold_of_im_nonpos (le_of_not_ge hz),Complex.norm_conj]
    rw [hn]
    exact tendsto_norm_cobounded_atTop
  have hfold' : Tendsto upperFold (cobounded ℂ)
      (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) :=
    tendsto_inf.mpr ⟨hfold,tendsto_principal.mpr (Eventually.of_forall upperFold_im_nonneg)⟩
  exact ⟨C.im,(Complex.continuous_im.tendsto C).comp (hC.comp hfold')⟩

#print axioms exists_tendsto_firstKindExtension_cobounded
#print axioms exists_tendsto_firstKindHarmonic_cobounded

end Cantor.InverseSpectral.Realization.FiniteGapData
