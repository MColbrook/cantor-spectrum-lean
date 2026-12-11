module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalGreenCutoffFormula
public import Cantor.InverseSpectral.InfiniteAbel.SmoothGapSeparator
public import Cantor.InverseSpectral.InfiniteAbel.InfiniteAbelMap

/-! # The literal harmonic step coordinate has an actual Green flux formula

An actual smooth compact separator is chosen strictly inside the given
gap while avoiding the actual divisor pole. Its Dirichlet solution and
the complement of the already constructed harmonic coordinate have
identical original carrier trace and bounds. Genuine bounded Dirichlet
uniqueness identifies them. The original Green representation therefore
gives the exact step value. Stokes/character identification is not assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

theorem exists_actual_step_green_formula (k : ℕ) {p : ℝ} (hp0 : 0≤p)
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    ∃ chi : ℂ → ℝ, ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ (∀ z,chi z∈Icc 0 1) ∧
      EqOn chi (fun z => 1-infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k z) (realCarrier E) ∧
      (chi (p : ℂ)=0 ∨ chi (p : ℂ)=1) ∧ (∀ᶠ z in 𝓝 (p : ℂ), Δ chi z=0) ∧
      1-infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) =
        chi (p : ℂ)+(1/(2*Real.pi))*(∫ z, originalDenjoyGreen D p z*Δ chi z) := by
  obtain ⟨alpha,beta,hla,hab,hbr,havoid⟩ := exists_inner_interval_avoiding_point (enum k).left_lt_right p
  have halpha : 0≤alpha := (hmin.2 (enum k).left_mem).trans hla.le
  let chi : ℂ → ℝ := physicalGapCutoff alpha beta halpha
  let omega : ℂ → ℝ := infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k
  have hchi : ContDiff ℝ ∞ chi := contDiff_physicalGapCutoff alpha beta halpha
  have hchis : HasCompactSupport chi := hasCompactSupport_physicalGapCutoff alpha beta halpha
  have hchiBound : ∀ z,chi z∈Icc 0 1 := physicalGapCutoff_range alpha beta halpha
  have hchiOut : ∀ z : ℂ, alpha+2≤‖z‖ → chi z=0 := fun _ hz => physicalGapCutoff_zero_outside alpha beta halpha hz
  have hDelta : ∀ᶠ z in 𝓝 (p : ℂ), Δ chi z=0 := physicalGapCutoff_laplacian_zero_near halpha hab hp0 havoid
  have hpval : chi (p : ℂ)=0 ∨ chi (p : ℂ)=1 := by
    rcases havoid with hpalpha | hbetap
    · exact Or.inr (physicalGapCutoff_one_left halpha hab hp0 hpalpha.le)
    · exact Or.inl (physicalGapCutoff_zero_right halpha hab (by simpa only [Complex.ofReal_re] using hbetap.le))
  have homega := infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden k
  have hLeftc : Continuous (fun z => 1-omega z) := continuous_const.sub homega.1
  have hLefth : HarmonicOnNhd (fun z => 1-omega z) (realCarrier E)ᶜ := by
    convert! (harmonicOnNhd_const (1 : ℝ)).sub homega.2.1 using 1
  have hLeftb : ∀ z, 1-omega z∈Icc 0 1 := by
    intro z
    have hbnd := homega.2.2.1 z
    constructor <;> change _ ≤ _ <;> dsimp only [omega,infiniteCoordinateFamily] at * <;> linarith [hbnd.1,hbnd.2]
  have hTrace : EqOn chi (fun z => 1-omega z) (realCarrier E) := by
    intro z hz
    have hzr : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
    have hw : omega z = if (enum k).right≤z.re then 1 else 0 :=
      infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k hz
    by_cases hright : (enum k).right≤z.re
    · have hcz : chi z=0 := physicalGapCutoff_zero_right halpha hab (hbr.le.trans hright)
      simp only [hw,if_pos hright,hcz,sub_self]
    · have hleft : z.re≤(enum k).left := by
        by_contra hn
        exact (enum k).not_mem ⟨lt_of_not_ge hn,lt_of_not_ge hright⟩ hz.2
      have hcz : chi z=1 := by
        rw [hzr]
        exact physicalGapCutoff_one_left halpha hab (hmin.2 hz.2) (hleft.trans hla.le)
      simp only [hw,if_neg hright,hcz,sub_zero]
  obtain ⟨H,hHc,hHb,hHh,hHt,hHinf,hFormula⟩ := exists_actual_physical_dirichlet_green_formula
    enum D labels ha hb hE hmin hU hk hk1 hden chi hchi hchis hchiOut zero_le_one hchiBound
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hEq : H=(fun z => 1-omega z) := bounded_harmonic_eq_of_same_homogeneous_trace hE hmin.1 hk hden0
    hHc hLeftc hHh hLefth hHb hLeftb (fun z hz => (hHt hz).trans (hTrace hz))
  refine ⟨chi,hchi,hchis,hchiBound,hTrace,hpval,hDelta,?_⟩
  have hF := hFormula p hp hDelta
  rw [hEq] at hF
  exact hF

#print axioms exists_actual_step_green_formula

end Cantor.InverseSpectral.InfiniteAbel
