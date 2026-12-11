module

public import Cantor.InverseSpectral.Realization.AbelianProduct
public import Cantor.InverseSpectral.PrimitiveBoundary

/-! # Genuine boundary values of the actual finite Abelian bilinear primitives

The endpoint derivative has an integrable singularity of exponent at least
-1/2. The remaining factors have actual finite boundary limits. The proved
Holder estimate constructs the primitive boundary value at every real
point, including every physical endpoint and every critical point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem abelianExponent_sum_mem (x : ℝ) :
    (∑u with D.criticalPrevertex u=x,D.abelianExponent u)∈Icc (-1/2:ℝ) 0 := by
  classical
  by_cases hx : ∃u,D.criticalPrevertex u=x
  · obtain ⟨u,rfl⟩ := hx
    have hfilter : Finset.univ.filter (fun v=>D.criticalPrevertex v=D.criticalPrevertex u)={u} := by
      ext v
      simp [D.criticalPrevertex_injective.eq_iff]
    rw [hfilter,Finset.sum_singleton]
    cases u with
    | none => norm_num [abelianExponent]
    | some u => obtain ⟨j,i⟩ := u;fin_cases i <;> norm_num [abelianExponent]
  · have hfilter : Finset.univ.filter (fun u=>D.criticalPrevertex u=x)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro u _ hu
      exact hx ⟨u,hu⟩
    rw [hfilter,Finset.sum_empty]
    norm_num

theorem exists_tendsto_abelianBilinearPrimitive_boundary (i : ℕ) (x : ℝ) :
    ∃v : ℂ,Tendsto (D.abelianBilinearPrimitive i)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 v) := by
  let u : ℝ := ∑v with D.criticalPrevertex v=x,D.abelianExponent v
  have hu := D.abelianExponent_sum_mem x
  obtain ⟨C,hC,hSC⟩ := exists_norm_schwarzChristoffelIntegrand_le
    D.criticalPrevertex D.abelianExponent x
  let M : ℝ := ‖D.finiteQuasimomentumBoundary x*(x:ℂ)^i‖+1
  have hM : 0<M := by dsimp [M];positivity
  have hfactor : Tendsto (fun z : ℂ=>D.finiteQuasimomentum z*z^i)
      (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (D.finiteQuasimomentumBoundary x*(x:ℂ)^i)) :=
    (D.tendsto_finiteQuasimomentum_boundary x).mul
      ((continuousAt_id.pow i).tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠz : ℂ in 𝓝[upperHalfPlaneSet] (x:ℂ),‖D.finiteQuasimomentum z*z^i‖≤M :=
    (hfactor.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun z hz=>hz.le)
  obtain ⟨r1,hr1,hs1⟩ := Metric.mem_nhdsWithin_iff.mp hSC
  obtain ⟨r2,hr2,hs2⟩ := Metric.mem_nhdsWithin_iff.mp hev
  apply Cantor.InverseSpectral.exists_tendsto_primitive_boundary_of_power_bound
    (fun z hz=>D.hasDerivAt_abelianBilinearPrimitive i hz)
    (u:=u) (C:=M*C) (ρ₀:=min r1 r2) (by dsimp [u];linarith [hu.1]) hu.2
    (mul_pos hM hC) (by simp) (lt_min hr1 hr2)
  intro z hz
  have hz1 : z∈Metric.ball (x:ℂ) r1 := Metric.ball_subset_ball (min_le_left _ _) hz.1
  have hz2 : z∈Metric.ball (x:ℂ) r2 := Metric.ball_subset_ball (min_le_right _ _) hz.1
  have hzne : z≠(x:ℂ) := by
    intro heq
    have him := hz.2
    simpa [heq] using him
  have hsc := hs1 ⟨hz1,hzne⟩
  have hfac := hs2 ⟨hz2,hz.2⟩
  change ‖D.inverseCurveRoot z‖≤C*dist z (x:ℂ)^u at hsc
  rw [abelianBilinearProduct,abelianDifferential,←mul_assoc,norm_mul]
  calc
    _ ≤ M*(C*dist z (x:ℂ)^u) := mul_le_mul hfac hsc (norm_nonneg _) hM.le
    _ = _ := by ring

def abelianBilinearBoundary (i : ℕ) (x : ℝ) : ℂ :=
  extendFrom upperHalfPlaneSet (D.abelianBilinearPrimitive i) (x:ℂ)

theorem tendsto_abelianBilinearPrimitive_boundary (i : ℕ) (x : ℝ) :
    Tendsto (D.abelianBilinearPrimitive i) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.abelianBilinearBoundary i x)) := by
  exact tendsto_extendFrom (D.exists_tendsto_abelianBilinearPrimitive_boundary i x)

theorem continuousOn_abelianBilinearExtension (i : ℕ) :
    ContinuousOn (extendFrom upperHalfPlaneSet (D.abelianBilinearPrimitive i))
      {z : ℂ|0≤z.im} := by
  apply continuousOn_extendFrom
  · intro z hz
    rwa [Complex.closure_setOfPred_lt_im]
  · intro z hz
    by_cases hzH : 0<z.im
    · exact ⟨D.abelianBilinearPrimitive i z,
        (D.hasDerivAt_abelianBilinearPrimitive i hzH).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds⟩
    · have hzim : z.im=0 := le_antisymm (not_lt.mp hzH) hz
      have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
      rw [heq]
      exact D.exists_tendsto_abelianBilinearPrimitive_boundary i z.re

theorem continuous_abelianBilinearBoundary (i : ℕ) : Continuous (D.abelianBilinearBoundary i) :=
  (D.continuousOn_abelianBilinearExtension i).comp_continuous Complex.continuous_ofReal (by simp)

#print axioms abelianExponent_sum_mem
#print axioms exists_tendsto_abelianBilinearPrimitive_boundary
#print axioms tendsto_abelianBilinearPrimitive_boundary
#print axioms continuousOn_abelianBilinearExtension
#print axioms continuous_abelianBilinearBoundary

end Cantor.InverseSpectral.Realization.FiniteGapData
