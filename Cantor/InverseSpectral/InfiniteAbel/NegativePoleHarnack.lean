module

public import Cantor.Operators.GreenPoleVariable
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # A genuine fixed-disc comparison of negative Green poles

The disc is contained in the negative half-plane and contains both real
negative poles p and -1. Canonical Harnack applied to the actual Green
function in its spatial variable, followed by proved Green symmetry,
compares the two pole values with one constant independent of the outer
Dirichlet domain and distant evaluation point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex InnerProductSpace Metric MeasureTheory Set TauCeti TopologicalSpace
open Cantor.Operators
open scoped Topology

def negativePoleDisc (p : ℝ) : Set ℂ := ball (((p-1)/2 : ℝ) : ℂ) ((1-p)/2)

theorem negativePoleDisc_subset {p : ℝ} (hp : p<0) {w : ℂ} (hw : w∈negativePoleDisc p) :
    w.re<0 ∧ ‖w‖<2-p := by
  have hr : 0<(1-p)/2 := by linarith
  have hd : ‖w-(((p-1)/2 : ℝ) : ℂ)‖<(1-p)/2 := by
    simpa only [negativePoleDisc,mem_ball,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (w-(((p-1)/2 : ℝ) : ℂ))
  simp only [sub_re,ofReal_re] at hre
  have hc : ‖((((p-1)/2 : ℝ) : ℂ))‖=(1-p)/2 := by
    rw [Complex.norm_real,Real.norm_of_nonpos (by linarith : (p-1)/2≤0)]
    ring
  have ht := norm_le_norm_sub_add w ((((p-1)/2 : ℝ) : ℂ))
  rw [hc] at ht
  constructor <;> linarith

theorem mem_negativePoleDisc {p : ℝ} (hp : p<0) :
    (p : ℂ)∈negativePoleDisc p ∧ (-1 : ℂ)∈negativePoleDisc p := by
  constructor
  · rw [negativePoleDisc,mem_ball,dist_eq_norm,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  · change (-1 : ℂ)∈ball (((p-1)/2 : ℝ) : ℂ) ((1-p)/2)
    rw [mem_ball,dist_eq_norm,show (-1 : ℂ)-(((p-1)/2 : ℝ) : ℂ)=((-1-(p-1)/2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith

theorem exists_negative_pole_green_comparison {p : ℝ} (hp : p<0) :
    ∃ C : ℝ, 0≤C ∧ ∀ (Ω : Opens ℂ), IsBounded (Ω : Set ℂ) →
      (∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w) →
      negativePoleDisc p⊆Ω → ∀ z∈Ω,z∉negativePoleDisc p →
      perronGreen Ω (p : ℂ) z≤C*perronGreen Ω (-1) z := by
  have hm := mem_negativePoleDisc hp
  have hK : IsCompact ({(p : ℂ),(-1 : ℂ)} : Set ℂ) :=
    (isCompact_singleton : IsCompact ({(-1 : ℂ)} : Set ℂ)).insert _
  have hsub : ({(p : ℂ),(-1 : ℂ)} : Set ℂ)⊆negativePoleDisc p := by
    intro w hw
    rcases hw with rfl | hw
    · exact hm.1
    · exact hw ▸ hm.2
  obtain ⟨C,hC,hComp⟩ := hK.harnack_inequality (isOpen_ball : IsOpen (negativePoleDisc p))
    ((convex_ball _ _).isPreconnected) hsub
  refine ⟨C,hC,?_⟩
  intro Ω hb hreg hDisc z hz hzn
  have hH : HarmonicOnNhd (perronGreen Ω z) (negativePoleDisc p) :=
    (harmonicOnNhd_perronGreen Ω.isOpen hb hz).mono (fun w hw=>⟨hDisc hw,by
      intro heq
      change w=z at heq
      exact hzn (heq ▸ hw)⟩)
  have h0 : ∀w∈negativePoleDisc p,0≤perronGreen Ω z w := fun w hw=>
    perronGreen_nonneg Ω.isOpen hb hz (hDisc hw) (by intro heq;exact hzn (heq ▸ hw))
  have h := hComp (perronGreen Ω z) hH h0 (p : ℂ) (by simp) (-1) (by simp)
  rw [perronGreen_symm hb hreg hz (hDisc hm.1),
    perronGreen_symm hb hreg hz (hDisc hm.2)] at h
  exact h

#print axioms negativePoleDisc_subset
#print axioms mem_negativePoleDisc
#print axioms exists_negative_pole_green_comparison

end Cantor.InverseSpectral.InfiniteAbel
