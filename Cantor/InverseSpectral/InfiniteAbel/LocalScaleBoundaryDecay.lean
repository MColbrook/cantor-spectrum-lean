module

public import Cantor.InverseSpectral.Realization.Boundary.HomogeneousDecay

/-! # Actual homogeneous boundary decay using density only up to the stated scale

Unlike a global zero-boundary assertion, this theorem needs zero data
only in the stated initial ball. The boundary set is intersected with
that ball's real diameter before applying the checked logarithmic
contraction. Only radii at most R enter the proof. Thus functions with different constants on the
two sides of a fixed gap have an actual common boundary modulus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem local_scale_homogeneous_boundary_geometric_decay {E : Set ℝ} (hE : IsClosed E)
    {c R kappa M : ℝ} (hR : 0<R) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → r≤R →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {u : ℂ→ℝ} (hu : SubharmonicOn u (ball (c:ℂ) R)) (hc : Continuous u)
    (hzero : ∀ξ∈realCarrier E,‖ξ-(c:ℂ)‖≤R → u ξ=0) (hM : 0≤M)
    (hbound : ∀z : ℂ,‖z-(c:ℂ)‖≤R → u z≤M) :
    ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤R/(8:ℝ)^n →
      u z≤M*(1-Real.log 2/densityBarrierDenominator kappa)^n := by
  let E' : Set ℝ := E∩Icc (c-R) (c+R)
  have hE' : IsClosed E' := hE.inter isClosed_Icc
  have hq : 0≤1-Real.log 2/densityBarrierDenominator kappa :=
    (densityBarrier_contraction_mem_Ioo hk hk1).1.le
  have hzero' : ∀ξ∈realCarrier E',u ξ=0 := by
    intro ξ hξ
    apply hzero ξ ⟨hξ.1,hξ.2.1⟩
    have hre : ξ=(ξ.re:ℂ) := Complex.ext (by simp) (by simp [hξ.1])
    rw [hre,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hξ.2.2.1],by linarith [hξ.2.2.2]⟩
  intro n
  induction n with
  | zero => simpa using hbound
  | succ n ih =>
    intro z hz
    let r : ℝ := R/(8:ℝ)^(n+1)
    have hr : 0<r := div_pos hR (pow_pos (by norm_num) _)
    have hscale : 8*r=R/(8:ℝ)^n := by
      dsimp only [r]
      rw [pow_succ]
      field_simp
    have h8rR : 8*r≤R := by
      rw [hscale]
      exact div_le_self hR.le (one_le_pow₀ (by norm_num : (1:ℝ)≤8))
    have hrR : r≤R := (by linarith : r≤8*r).trans h8rR
    have hden' : ENNReal.ofReal (kappa*r)≤volume (E'∩Ioo (c-r) (c+r)) :=
      (hden r hr hrR).trans (measure_mono (show E∩Ioo (c-r) (c+r)⊆E'∩Ioo (c-r) (c+r) from by
        intro x hx
        exact ⟨⟨hx.1,⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩⟩,hx.2⟩))
    have hcoef : 0≤M*(1-Real.log 2/densityBarrierDenominator kappa)^n :=
      mul_nonneg hM (pow_nonneg hq _)
    have hzsmall : ‖z-(c:ℂ)‖≤r := hz
    by_cases hzE : z∈realCarrier E'
    · rw [hzero' z hzE]
      exact mul_nonneg hM (pow_nonneg hq _)
    · have hlocal : SubharmonicOn u (localDenjoyDomain E' c r) := hu.mono (by
        intro w hw
        rw [mem_ball,dist_eq_norm]
        exact (by simpa only [mem_ball,dist_eq_norm] using hw.1 : ‖w-(c:ℂ)‖<8*r).trans_le h8rR)
      have hstep := boundary_density_contraction hE' (hE'.measurableSet.inter measurableSet_Icc)
        hr hk hk1 subset_rfl (homogeneous_interval_mass hE' hr hk hden') hlocal hcoef
        (fun w hw=>ih w (hscale ▸ (by
          exact (by simpa only [mem_ball,dist_eq_norm] using hw.1 : ‖w-(c:ℂ)‖<8*r).le)))
        (fun ξ hξ=>by
          rw [←hzero' ξ hξ]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (z:=z) ⟨by simpa only [mem_ball,dist_eq_norm] using
          hzsmall.trans_lt (by linarith : r<8*r),hzE⟩ hzsmall
      simpa only [pow_succ,mul_assoc] using hstep

#print axioms local_scale_homogeneous_boundary_geometric_decay

end Cantor.InverseSpectral.InfiniteAbel
