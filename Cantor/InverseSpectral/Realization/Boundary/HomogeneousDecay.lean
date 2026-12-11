module

public import Cantor.InverseSpectral.Realization.Boundary.Contraction

/-! # Constructed boundary-density sets and actual homogeneous contraction

The logarithmic barrier's measurable carrier is now the literal
intersection of the original closed set with a real interval. Its mass
bound follows from the actual homogeneity hypothesis. Continuity and zero
values on that carrier discharge the eventual boundary premises of the
comparison theorem. No harmonic-measure bound is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal

theorem homogeneous_interval_mass {E : Set ℝ} (hE : IsClosed E)
    {c r kappa : ℝ} (hr : 0<r) (hk : 0<kappa)
    (hden : ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) :
    kappa*r≤volume.real (E∩Icc (c-r) (c+r)) := by
  have hsubset : E∩Ioo (c-r) (c+r)⊆E∩Icc (c-r) (c+r) :=
    inter_subset_inter_right E Ioo_subset_Icc_self
  have hfinite : volume (E∩Icc (c-r) (c+r))≠∞ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
  have hmass := ENNReal.toReal_mono hfinite (hden.trans (measure_mono hsubset))
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hk.le hr.le),Measure.real] using hmass

theorem contraction_of_homogeneous_boundary {E : Set ℝ} (hE : IsClosed E)
    {c r kappa L : ℝ} (hr : 0<r) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {M : ℂ→ℝ} (hM : SubharmonicOn M (realCarrier E)ᶜ) (hcont : Continuous M)
    (hzero : ∀ξ∈realCarrier E, M ξ=0) (hL : 0≤L)
    (hbound : ∀z : ℂ, ‖z-(c:ℂ)‖≤8*r → M z≤L)
    {z : ℂ} (hz : ‖z-(c:ℂ)‖≤r) :
    M z≤L*(1-Real.log 2/densityBarrierDenominator kappa) := by
  by_cases hzE : z∈realCarrier E
  · rw [hzero z hzE]
    exact mul_nonneg hL (densityBarrier_contraction_mem_Ioo hk hk1).1.le
  · have hzΩ : z∈localDenjoyDomain E c r :=
      ⟨by simpa only [mem_ball,dist_eq_norm] using hz.trans_lt (by linarith : r<8*r),hzE⟩
    apply boundary_density_contraction hE (hE.measurableSet.inter measurableSet_Icc)
      hr hk hk1 subset_rfl
      (homogeneous_interval_mass hE hr hk hden)
      (hM.mono (fun _ hx => hx.2)) hL (fun q hq => hbound q (by
        exact (by simpa only [mem_ball,dist_eq_norm] using hq.1 : ‖q-(c:ℂ)‖<8*r).le))
      (fun ξ hξ => ?_) hzΩ hz
    rw [← hzero ξ hξ]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem homogeneous_boundary_geometric_decay {E : Set ℝ} (hE : IsClosed E)
    {c kappa R L : ℝ} (hR : 0<R) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {M : ℂ→ℝ} (hM : SubharmonicOn M (realCarrier E)ᶜ) (hcont : Continuous M)
    (hzero : ∀ξ∈realCarrier E, M ξ=0) (hL : 0≤L)
    (hbound : ∀z : ℂ, ‖z-(c:ℂ)‖≤R → M z≤L) :
    ∀n : ℕ, ∀z : ℂ, ‖z-(c:ℂ)‖≤R/(8:ℝ)^n →
      M z≤L*(1-Real.log 2/densityBarrierDenominator kappa)^n := by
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
    have hcoef : 0≤L*(1-Real.log 2/densityBarrierDenominator kappa)^n :=
      mul_nonneg hL (pow_nonneg (densityBarrier_contraction_mem_Ioo hk hk1).1.le _)
    have hstep := contraction_of_homogeneous_boundary hE hr hk hk1 (hden r hr)
      hM hcont hzero hcoef (fun w hw => ih w (hscale ▸ hw)) hz
    simpa only [pow_succ,mul_assoc] using hstep

#print axioms homogeneous_interval_mass
#print axioms contraction_of_homogeneous_boundary
#print axioms homogeneous_boundary_geometric_decay

end Cantor.InverseSpectral.Realization.Boundary
