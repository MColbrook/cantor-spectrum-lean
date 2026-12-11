module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower
public import TauCeti.Analysis.PDE.Harnack.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-! # A scale-independent local harmonic comparison across a real gap

Canonical Harnack on one fixed compact subset of a strip is transported
by the actual affine change of coordinates. The constant depends only on
the chosen relative radius, not on the gap center, its size or the
nonnegative harmonic function. This auxiliary can be applied to an actual
Denjoy-domain harmonic measure once that function has been constructed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric
open scoped Topology ENNReal

def gapStrip (c d : ℝ) : Set ℂ := {z | |z.re-c|<d}

theorem exists_strip_harnack_constant {r : ℝ} (hr : 0≤r) (hrone : r<1) :
    ∃C : ℝ, 0<C ∧ ∀ (c d : ℝ), 0<d → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (gapStrip c d) → (∀z∈gapStrip c d,0≤u z) →
      ∀z∈closedBall (c:ℂ) (d*r), u ((c:ℂ)+(d:ℂ)*I)≤C*u z := by
  let U : Set ℂ := {z | z.re∈Ioo (-1) 1}
  let K : Set ℂ := closedBall 0 r∪{I}
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : IsPreconnected U := by
    have hc : Convex ℝ U := (convex_Ioo (-1:ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
    exact hc.isPreconnected
  have hKc : IsCompact K := (isCompact_closedBall 0 r).union isCompact_singleton
  have hKU : K⊆U := by
    intro z hz
    rcases hz with hz|hz
    · have hnorm : ‖z‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hz
      have hre := (abs_re_le_norm z).trans hnorm
      exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
    · rcases mem_singleton_iff.mp hz with rfl
      norm_num [U]
  obtain ⟨C,hC,hcomp⟩ := hKc.harnack_inequality hUo hUc hKU
  refine ⟨C+1,by linarith,?_⟩
  intro c d hd u hu hn z hz
  let v : ℂ→ℝ := fun w=>u ((c:ℂ)+d • w)
  have hmap (w : ℂ) (hw : w∈U) : (c:ℂ)+d • w∈gapStrip c d := by
    change |((c:ℂ)+d • w).re-c|<d
    simp only [real_smul,smul_eq_mul,add_re,ofReal_re,mul_re,ofReal_im,zero_mul,sub_zero,
      add_sub_cancel_left]
    rw [abs_mul,abs_of_pos hd]
    have hwabs : |w.re|<1 := abs_lt.mpr hw
    nlinarith
  have hv : HarmonicOnNhd v U := by
    intro w hw
    exact (harmonicAt_comp_const_add_smul_iff (c:ℂ) hd.ne').mpr (hu _ (hmap w hw))
  have hvn : ∀w∈U,0≤v w := fun w hw=>hn _ (hmap w hw)
  let w : ℂ := (d⁻¹:ℝ) • (z-(c:ℂ))
  have hwK : w∈K := by
    left
    rw [mem_closedBall,dist_zero_right]
    dsimp [w]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos hd]
    have hzn : ‖z-(c:ℂ)‖≤d*r := mem_closedBall_iff_norm.mp hz
    exact (inv_mul_le_iff₀ hd).mpr hzn
  have hIK : I∈K := Or.inr (mem_singleton I)
  have hval := hcomp v hv hvn I hIK w hwK
  have hwz : (c:ℂ)+d • w=z := by
    dsimp [w]
    push_cast
    field_simp
    ring
  have hnonz : 0≤u z := by
    rw [←hwz]
    exact hvn w (hKU hwK)
  change u ((c:ℂ)+d • I)≤C*u ((c:ℂ)+d • w) at hval
  rw [hwz] at hval
  simpa only [real_smul,smul_eq_mul] using hval.trans (by nlinarith : C*u z≤(C+1)*u z)

theorem exists_local_harmonic_lower_constant :
    ∃a : ℝ, 0<a ∧ ∀ (c d kappa : ℝ) (A : Set ℝ), MeasurableSet A → 0<d →
      A⊆Icc (c-2*d) (c+2*d) → kappa*d/2≤volume.real A → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (gapStrip c d) → (∀z∈gapStrip c d,0≤u z) →
      upperHalfPlanePoissonIntegral (volume.restrict A) ((c:ℂ)+(d:ℂ)*I)≤
        u ((c:ℂ)+(d:ℂ)*I) →
      ∀z∈closedBall (c:ℂ) (d/2), a*kappa≤u z := by
  obtain ⟨C,hC,hcomp⟩ := exists_strip_harnack_constant (r:=1/2) (by norm_num) (by norm_num)
  refine ⟨(10*Real.pi*C)⁻¹,by positivity,?_⟩
  intro c d kappa A hA hd hsub hmass u hu hn hmajor z hz
  have hbase := (allocated_poisson_lower hA hd hsub hmass).trans hmajor
  have hval := hcomp c d hd u hu hn z (by simpa only [div_eq_mul_inv,one_mul] using hz)
  have hineq : kappa/(10*Real.pi)≤C*u z := hbase.trans hval
  have hgoal : kappa/(10*Real.pi*C)≤u z := by
    rw [div_mul_eq_div_div,div_le_iff₀ hC]
    simpa only [mul_comm] using hineq
  simpa only [div_eq_mul_inv,mul_comm] using hgoal

#print axioms exists_strip_harnack_constant
#print axioms exists_local_harmonic_lower_constant

end Cantor.InverseSpectral.HomogeneousPW
