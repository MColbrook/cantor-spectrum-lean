module

public import Cantor.InverseSpectral.DirectCauchy.NTMaximum.NearCarrier

/-! # Original-carrier contraction and iteration of actual Poisson bounds

This structural implication retains its literal Poisson input. It does
not assert that nontangential traces alone have already supplied that
input. The separate half-plane horizontal-slice argument supplies it.
The original carrier's proved density and the actual full-trace maximum
then give a contraction, iterated to zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

def originalCarrierContraction (kappa : ℝ) : ℝ :=
  1-((min kappa 1)^2/100)/(1024*Real.pi)

theorem originalCarrierContraction_nonneg {kappa : ℝ} (hk : 0<kappa) :
    0≤originalCarrierContraction kappa := by
  have hkap : 0<min kappa 1 := lt_min hk zero_lt_one
  have hkap1 : min kappa 1≤1 := min_le_right _ _
  have hs : (min kappa 1)^2≤1 := by nlinarith
  have hdiv : ((min kappa 1)^2/100)/(1024*Real.pi)≤1 := by
    apply (div_le_one (by positivity : 0<1024*Real.pi)).mpr
    nlinarith [Real.pi_gt_three]
  exact sub_nonneg.mpr hdiv

theorem originalCarrierContraction_lt_one {kappa : ℝ} (hk : 0<kappa) :
    originalCarrierContraction kappa<1 := by
  have hkap : 0<min kappa 1 := lt_min hk zero_lt_one
  have hdiv : 0<((min kappa 1)^2/100)/(1024*Real.pi) := by positivity
  dsimp only [originalCarrierContraction]
  linarith

variable {E : Set ℝ} [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
  (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  (nu : Measure (compactSpectrum E))
  (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)

include hE hmin hU hk hden hnu

theorem actual_original_subharmonic_poisson_contraction {u : ℂ→ℝ} {M : ℝ}
    (hM : 0≤M) (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (hpoisson : ∀z : ℂ,z.im≠0 → u z≤M*(1-
      (∫t in compactSpectrum E,upperHalfPlanePoissonKernel (upperFold z) t))) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p≤originalCarrierContraction kappa*M := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  have hK := isCompact_compactSpectrum hE hmin
  have hdK : ∀c∈compactSpectrum E,∀r : ℝ,0<r → r≤1 →
      (kap^2/100)*r≤volume.real (compactSpectrum E∩ball c r) := by
    intro c hc r hr hr1
    have ht := compactSpectrum_density hE hmin hkap hkap1 hd hc hr hr1
    have ht' := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at ht'
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  let q : ℝ := originalCarrierContraction kappa
  let v : ℂ→ℝ := fun z => u z-q*M
  have hOmega : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier hK.isClosed).isOpen_compl
  have hv : SubharmonicOn v (realCarrier (compactSpectrum E))ᶜ :=
    hu.sub_harmonicOnNhd (harmonicOnNhd_const (q*M)) hOmega
  have hvb : ∀z∈(realCarrier (compactSpectrum E))ᶜ,v z≤M-q*M := by
    intro z hz
    dsimp only [v]
    linarith [hub z hz]
  have hgood : ∀x∈compactSpectrum E,x∉(∅:Set ℝ) → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ),v z≤e := by
    intro x hx hn e he
    have hev := eventually_subharmonic_carrier_deficit hK.isClosed
      (by positivity : 0≤kap^2/100) hM hdK hu hub hpoisson hx
    filter_upwards [hev] with z hz
    change u z-q*M≤e
    change u z≤q*M at hz
    linarith
  have hmax := actual_original_bounded_subharmonic_ae_maximum hE hmin hU hk hden nu hnu
    (N:=∅) (by simp) hv hvb hgood
  intro p hp
  have hh := hmax p hp
  change u p-q*M≤0 at hh
  linarith

theorem actual_original_subharmonic_le_zero_of_poisson_bounds {u : ℂ→ℝ} {M : ℝ}
    (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (hpoisson : ∀B : ℝ,0≤B → (∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤B) →
      ∀z : ℂ,z.im≠0 → u z≤B*(1-
        (∫t in compactSpectrum E,upperHalfPlanePoissonKernel (upperFold z) t))) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p≤0 := by
  let B : ℝ := max M 0
  let q : ℝ := originalCarrierContraction kappa
  have hB : 0≤B := le_max_right _ _
  have hq : 0≤q := originalCarrierContraction_nonneg hk
  have hq1 : q<1 := originalCarrierContraction_lt_one hk
  have hbound : ∀n : ℕ,∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤q^n*B := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa only [pow_zero,one_mul] using (hub z hz).trans (le_max_left _ _)
    | succ n ih =>
      have hBn : 0≤q^n*B := mul_nonneg (pow_nonneg hq _) hB
      have hh := actual_original_subharmonic_poisson_contraction hE hmin hU hk hden nu hnu
        hBn hu ih (hpoisson (q^n*B) hBn ih)
      intro z hz
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hh z hz
  have ht : Tendsto (fun n : ℕ => q^n*B) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const B
  intro p hp
  exact ge_of_tendsto ht (Eventually.of_forall (fun n => hbound n p hp))

#print axioms originalCarrierContraction_nonneg
#print axioms originalCarrierContraction_lt_one
#print axioms actual_original_subharmonic_poisson_contraction
#print axioms actual_original_subharmonic_le_zero_of_poisson_bounds

end Cantor.InverseSpectral.DirectCauchy
