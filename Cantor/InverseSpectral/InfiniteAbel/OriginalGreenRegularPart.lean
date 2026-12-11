module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenReciprocity
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity

/-! # The genuine logarithmic pole and its constructed harmonic regular part

One actual bounded-prefix Perron Green function bounds the original
Green function from below. The common positive-boundary logarithmic
majorant bounds it from above. After adding log distance, these give
two-sided local boundedness at the pole. Canonical harmonic removability
constructs the regular part; its value is an actual punctured limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

def originalGreenRegularPart (D : ∀ n, FiniteGapData n) (p : ℝ) : ℂ → ℝ :=
  Function.update (fun z => originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖) (p : ℂ)
    (limUnder (𝓝[≠] (p : ℂ)) (fun z => originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖))

theorem originalGreenRegularPart_of_ne (D : ∀ n, FiniteGapData n) (p : ℝ) {z : ℂ}
    (hz : z ≠ (p : ℂ)) :
    originalGreenRegularPart D p z = originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖ :=
  Function.update_of_ne hz _ _

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

include ha hb hE hmin hU hk hden

theorem originalGreen_add_log_locally_bounded {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (p : ℂ))
      (fun z => |originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖|) := by
  let A : Set ℝ := E ∩ Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hm : 0 < volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden)
    exact hk.trans_le (by simpa only [A, mul_one, zero_sub, zero_add] using hmass)
  have hbA : IsBounded A := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).isBounded.subset
    (fun _ hx => hx.2)
  let d : ℝ := |p|+1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hinterval : A ⊆ Icc (p-2*d) (p+2*d) := by
    intro x hx
    dsimp only [d]
    constructor <;> linarith [hx.2.1, hx.2.2, le_abs_self p, neg_le_abs p, abs_nonneg p]
  let B : ℝ := ‖(p : ℂ)‖+2
  have hB : 0 < B := by dsimp only [B]; positivity
  let C : ℝ := 1+Real.log (8*d/volume.real A)+Real.log B
  have hupper {z : ℂ} (hz : z ∈ ball (p : ℂ) 1) (hzp : z ≠ (p : ℂ)) :
      originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖ ≤ C := by
    have hdist : ‖z-(p : ℂ)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
    have hpot : boundaryLogPotential A z ≤ Real.log B :=
      boundaryLogPotential_le_log_of_distance_le hA hbA hm hB (fun a ha => by
        have ha1 : ‖(a : ℂ)‖ ≤ 1 := by
          rw [norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ha.2
        have htri : ‖z-(a : ℂ)‖ ≤ ‖z-(p : ℂ)‖+‖(p : ℂ)-(a : ℂ)‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (z-(p : ℂ)) ((p : ℂ)-(a : ℂ))
        have hpa : ‖(p : ℂ)-(a : ℂ)‖ ≤ ‖(p : ℂ)‖+1 :=
          (norm_sub_le _ _).trans (add_le_add le_rfl ha1)
        dsimp only [B]
        linarith)
    have hG : originalDenjoyGreen D p z ≤ logGreenMajorant A p d z := by
      apply ciSup_le
      intro n
      exact originalGreenStage_le_logGreenMajorant D hA hd
        (fun n x hx => labeled_prefix_bands_contains_original hmin enum D labels ha hb n hx.1)
        hinterval hm n hzp
    dsimp only [logGreenMajorant, C] at hG ⊢
    linarith
  obtain ⟨N, hN⟩ := (eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hp).exists
  let Ω : Set ℂ := (D N).boundedDenjoyDomain (FiniteGapData.denjoyGreenRadius p 0)
  have hΩ : IsOpen Ω := (D N).isOpen_boundedDenjoyDomain _
  have hbΩ : IsBounded Ω := (D N).isBounded_boundedDenjoyDomain _
  have hpΩ : (p : ℂ) ∈ Ω := (D N).real_pole_mem_boundedDenjoy hN 0
  let P : ℂ → ℝ := perronSolution Ω (poleLog (p : ℂ))
  have hPc : ContinuousAt P (p : ℂ) := (harmonicOnNhd_perronPoleLog hΩ hbΩ hpΩ _ hpΩ).1.continuousAt
  have hlower {z : ℂ} (hzΩ : z ∈ Ω) (hzp : z ≠ (p : ℂ)) :
      P z ≤ originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖ := by
    have hfinite : (D N).finiteDenjoyGreen p z ≤ originalDenjoyGreen D p z := by
      calc
        _ = originalGreenStage D p N z := (ite_eq_left hN).symm
        _ ≤ _ := le_ciSup (originalGreen_range_bddAbove enum D labels ha hb hE hmin hk hden p z) N
    have hbounded := ((D N).boundedGreen_le_finiteDenjoyGreen hN hpΩ hzΩ hzp).trans hfinite
    dsimp only [perronGreen, poleLog] at hbounded
    dsimp only [P]
    linarith
  obtain ⟨L, hL⟩ := hPc.tendsto.isBoundedUnder_ge
  have hL' : ∀ᶠ z in 𝓝 (p : ℂ), L ≤ P z := Filter.eventually_map.1 hL
  refine ⟨max C (-L), ?_⟩
  change ∀ᶠ z in 𝓝[≠] (p : ℂ), |originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖| ≤ max C (-L)
  have hball : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ ball (p : ℂ) 1 := ball_mem_nhds _ (by norm_num)
  have hΩmem : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ Ω := hΩ.mem_nhds hpΩ
  filter_upwards [hL'.filter_mono nhdsWithin_le_nhds,
    hball.filter_mono nhdsWithin_le_nhds,
    hΩmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hLz hz1 hzΩ hzp
  apply abs_le.mpr
  constructor
  · have hlow := hLz.trans (hlower hzΩ hzp)
    linarith [le_max_right C (-L)]
  · exact (hupper hz1 hzp).trans (le_max_left _ _)

theorem harmonicOnNhd_originalGreenRegularPart {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    HarmonicOnNhd (originalGreenRegularPart D p) (realCarrier E)ᶜ := by
  have hclosed : IsClosed (realCarrier E) :=
    (isClosed_eq continuous_im continuous_const).inter (hE.preimage continuous_re)
  have hlog := harmonicOnNhd_log_norm_sub_of_finrank_eq_two (by simp) (p : ℂ)
  have hreg : HarmonicOnNhd (fun z => originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖)
      ((realCarrier E)ᶜ \ {(p : ℂ)}) := by
    intro z hz
    exact (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hp z hz).add
      (hlog z hz.2)
  exact harmonicOnNhd_update_limUnder_of_isBoundedUnder (by simp)
    (hclosed.isOpen_compl.mem_nhds hp) hreg
    (originalGreen_add_log_locally_bounded enum D labels ha hb hE hmin hU hk hden hp)

theorem tendsto_originalGreen_add_log {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    Tendsto (fun z => originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖)
      (𝓝[≠] (p : ℂ)) (𝓝 (originalGreenRegularPart D p (p : ℂ))) := by
  have hclosed : IsClosed (realCarrier E) :=
    (isClosed_eq continuous_im continuous_const).inter (hE.preimage continuous_re)
  have hcont : Tendsto (originalGreenRegularPart D p) (𝓝[≠] (p : ℂ))
      (𝓝 (originalGreenRegularPart D p (p : ℂ))) :=
    (harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden
      hp _ hp).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply hcont.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact originalGreenRegularPart_of_ne D p hz

#print axioms originalGreenRegularPart_of_ne
#print axioms originalGreen_add_log_locally_bounded
#print axioms harmonicOnNhd_originalGreenRegularPart
#print axioms tendsto_originalGreen_add_log

end Cantor.InverseSpectral.InfiniteAbel
