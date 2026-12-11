module

public import Cantor.InverseSpectral.Comb.Symmetric.AxisLimit
public import Cantor.InverseSpectral.Comb.VaryingFinite.PhysicalIdentification
public import Cantor.InverseSpectral.Comb.ForwardOriginUniqueness

/-! # Actual interior origin sequences from the derived negative boundary

The graph closure argument uses the actual upper limits at negative
spectral points, and the proved imaginary-axis limit at zero. It produces
a genuine interior sequence for the normalized-uniqueness theorem.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem exists_interior_origin_sequence_of_negative_limits {A : ℂ → ℂ} {B : ℝ → ℂ}
    (hB : Tendsto B (𝓝[>] 0) (𝓝 0))
    (hA : ∀y : ℝ,0<y →
      Tendsto A (𝓝[upperHalfPlaneSet] (((-(y^2):ℝ)):ℂ)) (𝓝 (B y))) :
    ∃a : ℕ → ℂ,(∀n,a n∈upperHalfPlaneSet) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto (A ∘ a) atTop (𝓝 0) := by
  let graph : Set (ℂ × ℂ) := (fun z : ℂ => (z,A z)) '' upperHalfPlaneSet
  have hpoints (y : ℝ) (hy : 0<y) : (((( -(y^2):ℝ):ℂ)),B y)∈closure graph := by
    have hid : Tendsto (fun z : ℂ => z)
        (𝓝[upperHalfPlaneSet] (((-(y^2):ℝ)):ℂ)) (𝓝 (((-(y^2):ℝ)):ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto (hid.prodMk_nhds (hA y hy))
      (by filter_upwards [self_mem_nhdsWithin] with z hz; exact ⟨z,hz,rfl⟩)
  have hleft : Tendsto (fun y : ℝ => (((-(y^2):ℝ)):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => (((-(y^2):ℝ)):ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_id.pow 2).neg)
    simpa only [zero_pow (by decide : 2≠0),neg_zero,Complex.ofReal_zero]
      using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero : (0:ℂ × ℂ)∈closure graph := by
    apply isClosed_closure.mem_of_tendsto (hleft.prodMk_nhds hB)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hpoints y hy
  obtain ⟨u,hu,hulim⟩ := mem_closure_iff_seq_limit.mp hzero
  choose a haH haval using hu
  refine ⟨a,haH,?_,?_⟩
  · have h := (continuous_fst.tendsto (0:ℂ × ℂ)).comp hulim
    change Tendsto (fun n => (u n).1) atTop (𝓝 (0:ℂ)) at h
    have he : (fun n => (u n).1)=a := funext (fun n => by rw [←haval n])
    simpa only [he,Prod.fst_zero] using h
  · have h := (continuous_snd.tendsto (0:ℂ × ℂ)).comp hulim
    change Tendsto (fun n => (u n).2) atTop (𝓝 (0:ℂ)) at h
    have he : (fun n => (u n).2)=A ∘ a := funext (fun n => by rw [←haval n];rfl)
    simpa only [he,Prod.snd_zero] using h

theorem exists_symmetric_limit_interior_origin_sequence {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hbij : BijOn F upperHalfPlaneSet Q.symmetricDomain)
    (hIm : ∀w∈upperHalfPlaneSet,w.im≤(F w).im)
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0) :
    ∃a : ℕ → ℂ,(∀n,a n∈upperHalfPlaneSet) ∧
      Tendsto a atTop (𝓝 0) ∧
      Tendsto ((F ∘ spectralPrincipalRoot) ∘ a) atTop (𝓝 0) :=
  exists_interior_origin_sequence_of_negative_limits
    (tendsto_pick_limit_axis_origin Q D hFd hconv hbij hIm haxis)
    (fun y hy => spectralPullback_negative_upper_limit hFd hy)

#print axioms exists_interior_origin_sequence_of_negative_limits
#print axioms exists_symmetric_limit_interior_origin_sequence

end Cantor.InverseSpectral.Comb
