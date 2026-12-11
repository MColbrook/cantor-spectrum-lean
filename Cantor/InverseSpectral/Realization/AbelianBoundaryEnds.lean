module

public import Cantor.InverseSpectral.Realization.AbelianPrimitiveInfinity
public import Cantor.InverseSpectral.Realization.AbelianPrimitiveBoundary
public import Cantor.InverseSpectral.BoundaryInfinity
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exact two-end boundary jump of the actual finite Abelian bilinear primitive

The actual common infinity remainder passes to genuine real boundary
values. All non-top rows have zero jump. In the top row the principal
logarithm contributes exactly pi on the negative axis and zero on the
positive axis. No global period identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_clog_real_upper {x : ℝ} (hx : x≠0) :
    Tendsto Complex.log (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (Complex.log (x:ℂ))) := by
  have hid : Tendsto (fun z : ℂ=>z) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (x:ℂ)) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠz : ℂ in 𝓝[upperHalfPlaneSet] (x:ℂ),0≤z.im := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz.le
  exact hid.clog_of_im_nonneg him (by exact_mod_cast hx)

theorem tendsto_cpow_real_upper (c : ℂ) {x : ℝ} (hx : x≠0) :
    Tendsto (fun z : ℂ=>z^c) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((x:ℂ)^c)) := by
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx
  rw [Complex.cpow_def_of_ne_zero hx0]
  apply (((tendsto_clog_real_upper hx).mul_const c).cexp).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z≠0 := by intro heq;simpa [heq] using hz
  exact (Complex.cpow_def_of_ne_zero hz0 c).symm

theorem tendsto_abelianBilinearLeadingPrimitive_boundary (i : ℕ) {x : ℝ} (hx : x≠0) :
    Tendsto (D.abelianBilinearLeadingPrimitive i) (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.abelianBilinearLeadingPrimitive i (x:ℂ))) := by
  change Tendsto (fun z : ℂ=>if i+1=N then Complex.log z else
    z^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)/(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)) _
      (𝓝 (if i+1=N then Complex.log (x:ℂ) else
        (x:ℂ)^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)/(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)))
  by_cases htop : i+1=N
  · simp only [ite_eq_left htop]
    exact tendsto_clog_real_upper hx
  · simp only [ite_eq_right htop]
    exact (tendsto_cpow_real_upper _ hx).div_const _

theorem tendsto_abelianBilinearLeadingPrimitive_zero {i : ℕ} (hi : i<N) (htop : i+1≠N) :
    Tendsto (D.abelianBilinearLeadingPrimitive i) (cobounded ℂ) (𝓝 0) := by
  have hi' : (i:ℝ)+1<(N:ℝ) := by exact_mod_cast lt_of_le_of_ne (Nat.succ_le_of_lt hi) htop
  have hneg : (i:ℝ)-(N:ℝ)+1<0 := by linarith
  have hpow : Tendsto (fun z : ℂ=>z^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)) (cobounded ℂ) (𝓝 0) := by
    apply squeeze_zero_norm' _ (TauCeti.tendsto_norm_rpow_cobounded hneg)
    exact Filter.Eventually.of_forall (fun z=>le_of_eq (Complex.norm_cpow_real z _))
  change Tendsto (fun z : ℂ=>if i+1=N then Complex.log z else
    z^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)/(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)) (cobounded ℂ) (𝓝 0)
  simp only [ite_eq_right htop]
  simpa only [zero_div] using! hpow.div_const (((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)

theorem exists_abelianBilinear_boundary_end_limits {i : ℕ} (hi : i<N) :
    ∃v : ℝ,
      Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i x).im) atTop (𝓝 v) ∧
      Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i x).im) atBot
        (𝓝 (v+if i+1=N then Real.pi else 0)) := by
  obtain ⟨C,hC⟩ := D.exists_tendsto_abelianBilinearPrimitive_remainder hi
  have habs : Tendsto (fun x : ℝ=>|x|) atTop atTop :=
    tendsto_atTop_mono (fun x=>le_abs_self x) tendsto_id
  have habsBot : Tendsto (fun x : ℝ=>|x|) atBot atTop := by
    simpa only [Function.comp_def,abs_neg] using habs.comp tendsto_neg_atBot_atTop
  by_cases htop : i+1=N
  · have hC' : Tendsto (fun z : ℂ=>D.abelianBilinearPrimitive i z-Complex.log z)
        (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 C) := by
      simpa only [abelianBilinearLeadingPrimitive,ite_eq_left htop] using hC
    have hboundary (x : ℝ) (hx : x≠0) :
        Tendsto (fun z : ℂ=>D.abelianBilinearPrimitive i z-Complex.log z)
          (𝓝[upperHalfPlaneSet] (x:ℂ))
          (𝓝 (D.abelianBilinearBoundary i x-Complex.log (x:ℂ))) :=
      (D.tendsto_abelianBilinearPrimitive_boundary i x).sub (tendsto_clog_real_upper hx)
    have hright := Cantor.InverseSpectral.tendsto_boundaryValue_atInfinity hC' habs
      ((eventually_gt_atTop (0:ℝ)).mono (fun x hx=>hboundary x hx.ne'))
    have hleft := Cantor.InverseSpectral.tendsto_boundaryValue_atInfinity hC' habsBot
      ((eventually_lt_atBot (0:ℝ)).mono (fun x hx=>hboundary x hx.ne))
    have hr : Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i x).im-(Complex.log (x:ℂ)).im)
        atTop (𝓝 C.im) := by
      simpa only [Complex.sub_im] using! (Complex.continuous_im.tendsto C).comp hright
    have hl : Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i x).im-(Complex.log (x:ℂ)).im)
        atBot (𝓝 C.im) := by
      simpa only [Complex.sub_im] using! (Complex.continuous_im.tendsto C).comp hleft
    refine ⟨C.im,?_,?_⟩
    · apply hr.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simp [Complex.log_im,Complex.arg_ofReal_of_nonneg hx.le]
    · simp only [ite_eq_left htop]
      apply (hl.add_const Real.pi).congr'
      filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
      simp [Complex.log_im,Complex.arg_ofReal_of_neg hx]
  · have hzero := (D.tendsto_abelianBilinearLeadingPrimitive_zero hi htop).mono_left
      (inf_le_left : cobounded ℂ⊓𝓟 upperHalfPlaneSet≤cobounded ℂ)
    have hJ : Tendsto (D.abelianBilinearPrimitive i) (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 C) := by
      simpa only [sub_add_cancel,add_zero] using hC.add hzero
    have hright := Cantor.InverseSpectral.tendsto_boundaryValue_atInfinity hJ habs
      (Filter.Eventually.of_forall (fun x=>D.tendsto_abelianBilinearPrimitive_boundary i x))
    have hleft := Cantor.InverseSpectral.tendsto_boundaryValue_atInfinity hJ habsBot
      (Filter.Eventually.of_forall (fun x=>D.tendsto_abelianBilinearPrimitive_boundary i x))
    refine ⟨C.im,(Complex.continuous_im.tendsto C).comp hright,?_⟩
    simpa only [ite_eq_right htop,add_zero,Function.comp_def] using!
      (Complex.continuous_im.tendsto C).comp hleft

#print axioms tendsto_clog_real_upper
#print axioms tendsto_cpow_real_upper
#print axioms tendsto_abelianBilinearLeadingPrimitive_boundary
#print axioms tendsto_abelianBilinearLeadingPrimitive_zero
#print axioms exists_abelianBilinear_boundary_end_limits

end Cantor.InverseSpectral.Realization.FiniteGapData
