module

public import Cantor.InverseSpectral.DirectCauchy.CarrierDataExtension
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.LiteralExtension
public import TauCeti.Topology.Semicontinuity.Approximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual carrier approximation of extended lower semicontinuous data

The canonical TauCeti bounded-continuous monotone approximation supplies
actual ambient nonnegative approximants. Their restrictions have the
required ambient zero-extension Lp bounds. Comparisons with toReal are
used only almost everywhere on the actual finite-value set. Dominated
convergence gives the actual L1 errors and point harmonic integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal NNReal

theorem exists_lsc_carrier_approximation {K : Set ℝ} (hK : IsClosed K)
    {Phi : ℝ→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfinite : ∀ᵐ(t : ℝ) ∂volume,Phi t<∞) {P : ℝ≥0∞}
    (hLp : MemLp (fun t : ℝ => (Phi t).toReal) P volume) :
    ∃f : ℕ→C(K,ℝ), (∀n x,0≤f n x) ∧
      Monotone (fun n => (f n : K→ℝ)) ∧
      (∀n x,ENNReal.ofReal (f n x)≤Phi x.val) ∧
      (∀x : K,Phi x.val≠∞ → Tendsto (fun n => f n x) atTop (𝓝 (Phi x.val).toReal)) ∧
      ∀n,MemLp (zeroExtendCarrierData (f n)) P volume ∧
        eLpNorm (zeroExtendCarrierData (f n)) P volume≤eLpNorm (fun t => (Phi t).toReal) P volume := by
  obtain ⟨g,hgm,hgs⟩ := hPhi.exists_boundedContinuous_monotone_iSup_eq
  let f : ℕ→C(K,ℝ) := fun n => ⟨fun x => (g n x.val:ℝ),
    (NNReal.continuous_coe.comp (g n).continuous).comp continuous_subtype_val⟩
  have hf0 : ∀n x,0≤f n x := fun n x => (g n x.val).property
  have hfle : ∀n x,ENNReal.ofReal (f n x)≤Phi x.val := by
    intro n x
    change ENNReal.ofReal (g n x.val:ℝ)≤Phi x.val
    rw [ENNReal.ofReal_coe_nnreal,←hgs x.val]
    exact le_iSup (fun n => (g n x.val:ℝ≥0∞)) n
  refine ⟨f,hf0,?_,hfle,?_,?_⟩
  · intro m n hmn x
    have hnn : g m x.val≤g n x.val := ENNReal.coe_le_coe.mp (hgm hmn x.val)
    exact_mod_cast hnn
  · intro x hx
    have ht := tendsto_atTop_iSup (fun m n hmn => hgm hmn x.val)
    rw [hgs x.val] at ht
    simpa only [f,ContinuousMap.coe_mk,ENNReal.coe_toReal] using!
      (ENNReal.continuousAt_toReal hx).tendsto.comp ht
  · intro n
    have hfm : AEStronglyMeasurable (zeroExtendCarrierData (f n)) volume :=
      (measurable_zeroExtendCarrierData hK (f n)).aestronglyMeasurable
    have hb : ∀ᵐ(t : ℝ) ∂volume,‖zeroExtendCarrierData (f n) t‖≤(Phi t).toReal := by
      filter_upwards [hfinite] with t ht
      by_cases htK : t∈K
      · simp only [zeroExtendCarrierData,dif_pos htK,Real.norm_eq_abs,abs_of_nonneg (hf0 n ⟨t,htK⟩)]
        exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp (hfle n ⟨t,htK⟩)
      · simp only [zeroExtendCarrierData,dif_neg htK,norm_zero]
        exact ENNReal.toReal_nonneg
    exact ⟨hLp.mono' hfm hb,eLpNorm_mono_ae_real hfm hb⟩

theorem continuous_carrier_L1_error_tendsto {K : Set ℝ} (m : Measure K)
    {Phi : ℝ→ℝ≥0∞} (hfinite : ∀ᵐx ∂m,Phi x.val<∞)
    (hPhiI : Integrable (fun x : K => (Phi x.val).toReal) m)
    (f : ℕ→C(K,ℝ)) (hf0 : ∀n x,0≤f n x)
    (hfle : ∀n x,ENNReal.ofReal (f n x)≤Phi x.val)
    (hft : ∀x : K,Phi x.val≠∞ → Tendsto (fun n => f n x) atTop (𝓝 (Phi x.val).toReal)) :
    (∀n,Integrable (f n) m) ∧
      Tendsto (fun n => ∫x,‖f n x-(Phi x.val).toReal‖∂m) atTop (𝓝 0) := by
  have hb (n : ℕ) : ∀ᵐx ∂m,‖f n x‖≤(Phi x.val).toReal := by
    filter_upwards [hfinite] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 n x)]
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (hfle n x)
  have hfi (n : ℕ) : Integrable (f n) m :=
    hPhiI.mono' (f n).continuous.measurable.aestronglyMeasurable (hb n)
  refine ⟨hfi,?_⟩
  have hd := tendsto_integral_of_dominated_convergence
    (μ:=m) (F:=fun n x => ‖f n x-(Phi x.val).toReal‖) (f:=fun _ => (0:ℝ))
    (fun x => (Phi x.val).toReal)
    (fun n => ((hfi n).aestronglyMeasurable.sub hPhiI.aestronglyMeasurable).norm) hPhiI ?_ ?_
  · simpa only [integral_zero] using! hd
  · intro n
    filter_upwards [hfinite] with x hx
    have hle := (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (hfle n x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _),abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hf0 n x]
  · filter_upwards [hfinite] with x hx
    simpa only [sub_self,norm_zero] using! ((hft x hx.ne).sub_const (Phi x.val).toReal).norm

theorem actual_original_lsc_harmonic_approximation {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    {Phi : ℝ→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfiniteVol : ∀ᵐ(t : ℝ) ∂volume,Phi t<∞)
    (hfiniteNu : ∀ᵐx ∂nu,Phi x.val<∞)
    (hPhiI : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu)
    {P : ℝ≥0∞} (hLp : MemLp (fun t : ℝ => (Phi t).toReal) P volume) :
    ∃f : ℕ→C(compactSpectrum E,ℝ),(∀n x,0≤f n x) ∧
      Monotone (fun n => (f n : compactSpectrum E→ℝ)) ∧
      (∀n,MemLp (zeroExtendCarrierData (f n)) P volume ∧
        eLpNorm (zeroExtendCarrierData (f n)) P volume≤eLpNorm (fun t => (Phi t).toReal) P volume) ∧
      (∀n,Integrable (f n) nu) ∧
      Tendsto (fun n => ∫x,‖f n x-(Phi x.val).toReal‖∂nu) atTop (𝓝 0) ∧
      ∀p∈(realCarrier (compactSpectrum E))ᶜ,
        Tendsto (fun n => boundaryHarmonicIntegral mu (f n) p) atTop
          (𝓝 (boundaryHarmonicIntegral mu (fun x => (Phi x.val).toReal) p)) := by
  letI : CompactSpace (compactSpectrum E) :=
    isCompact_iff_compactSpace.mp (isCompact_compactSpectrum hE hmin)
  obtain ⟨f,hf0,hfm,hfle,hft,hflp⟩ := exists_lsc_carrier_approximation
    (isClosed_compactSpectrum hE hmin) hPhi hfiniteVol hLp
  obtain ⟨hfi,herror⟩ := continuous_carrier_L1_error_tendsto nu hfiniteNu hPhiI f hf0 hfle hft
  refine ⟨f,hf0,hfm,hflp,hfi,herror,?_⟩
  intro p hp
  obtain ⟨C,hC,hdom,hrev,hac,hrevac⟩ := harmonic_measures_point_infinity_comparable
    (isClosed_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
    (fun f hf => actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf)
    hp (hmu p) hnu
  have hfinitePoint : ∀ᵐx ∂mu p,Phi x.val<∞ := hac.ae_le hfiniteNu
  have hPhiPoint : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) (mu p) :=
    hPhiI.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  unfold boundaryHarmonicIntegral
  apply tendsto_integral_of_dominated_convergence (fun x => (Phi x.val).toReal)
    (fun n => (f n).continuous.measurable.aestronglyMeasurable) hPhiPoint
  · intro n
    filter_upwards [hfinitePoint] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 n x)]
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (hfle n x)
  · filter_upwards [hfinitePoint] with x hx
    exact hft x hx.ne

#print axioms exists_lsc_carrier_approximation
#print axioms continuous_carrier_L1_error_tendsto
#print axioms actual_original_lsc_harmonic_approximation

end Cantor.InverseSpectral.DirectCauchy
