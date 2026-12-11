module

public import Cantor.InverseSpectral.DirectCauchy.HomogeneousMeasurableExtension
public import Cantor.InverseSpectral.DirectCauchy.DenjoySubharmonic
public import Cantor.InverseSpectral.InfiniteAbel.LocalScaleBoundaryDecay

/-! # Actual geometric decay for Dirichlet tests with local zero trace

Continuity, nonnegativity and local zero carrier values derive genuine
subharmonicity across the carrier. The proved logarithmic capacity
contraction then gives a uniform geometric decay. The original-data
application constructs the actual range-preserving Dirichlet solution
and rewrites it as the actual point harmonic-measure integral.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem dirichlet_local_zero_geometric_decay {K : Set ℝ} (hK : IsClosed K)
    {c R kappa M : ℝ} (hR : 0<R) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → r≤R →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (c-r) (c+r)))
    {u : ℂ→ℝ} (huc : Continuous u) (huh : HarmonicOnNhd u (realCarrier K)ᶜ)
    (hu0 : ∀z,0≤u z) (hzero : ∀z∈realCarrier K,‖z-(c:ℂ)‖≤R → u z=0)
    (hM : 0≤M) (hbound : ∀z,‖z-(c:ℂ)‖≤R → u z≤M) :
    ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤R/(8:ℝ)^n →
      u z≤M*(1-Real.log 2/densityBarrierDenominator kappa)^n := by
  have hsub : SubharmonicOn u (ball (c:ℂ) R) :=
    denjoy_subharmonicOn hK isOpen_ball huc.continuousOn huh
      (fun z _ => hu0 z) (fun z hz => hzero z hz.2 (mem_ball_iff_norm.mp hz.1).le)
  exact local_scale_homogeneous_boundary_geometric_decay hK hR hk hk1 hden
    hsub huc hzero hM hbound

theorem actual_homogeneous_harmonic_zero_test_decay {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃q : ℝ,q∈Ioo 0 1 ∧ ∀c∈compactSpectrum E,∀R : ℝ,0<R → R≤1 →
      ∀f : C(compactSpectrum E,ℝ),(∀x,f x∈Icc 0 1) →
        (∀x : compactSpectrum E,|x.val-c|≤R → f x=0) →
        ∀n : ℕ,∀p : ℂ,‖p-(c:ℂ)‖≤R/(8:ℝ)^n → (∫x,f x∂mu p)≤q^n := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk (by norm_num)
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  let eta : ℝ := kap^2/100
  have heta : 0<eta := by dsimp only [eta];positivity
  have heta1 : eta≤1 := by
    have hkap0 := hkap.le
    have hsq : kap*kap≤1*1 := mul_le_mul hkap1 hkap1 hkap0 zero_le_one
    dsimp only [eta]
    nlinarith [hsq]
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator eta
  refine ⟨q,densityBarrier_contraction_mem_Ioo heta heta1,?_⟩
  intro c hc R hR hR1 f hf hzero n p hp
  obtain ⟨enum,D,labels,ha,hb,croot,hcroot,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
    exists_actual_range_preserving_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f
      (by norm_num : (0:ℝ)≤1) hf
  let W : BoundedDirichletInfinityWitness (compactSpectrum E) f :=
    ⟨H,hHc,⟨1,fun z => by rw [abs_of_nonneg (hHb z).1];exact (hHb z).2⟩,hHh,htrace,L,hL⟩
  rw [(hmu p).2.2 f W]
  have hz : ∀z∈realCarrier (compactSpectrum E),‖z-(c:ℂ)‖≤R → H z=0 := by
    intro z hzin hdist
    have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzin.1])
    rw [hzr,htrace ⟨z.re,hzin.2⟩]
    apply hzero
    rw [hzr,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hdist
    exact hdist
  have hdecay := dirichlet_local_zero_geometric_decay (isClosed_compactSpectrum hE hmin)
    hR heta heta1 (fun r hr hrR => compactSpectrum_density hE hmin hkap hkap1 hd hc hr (hrR.trans hR1))
    hHc hHh (fun z => (hHb z).1) hz (by norm_num : (0:ℝ)≤1) (fun z _ => (hHb z).2) n p hp
  simpa only [one_mul] using! hdecay

#print axioms dirichlet_local_zero_geometric_decay
#print axioms actual_homogeneous_harmonic_zero_test_decay

end Cantor.InverseSpectral.DirectCauchy
