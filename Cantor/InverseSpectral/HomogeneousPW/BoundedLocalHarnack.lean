module

public import Cantor.InverseSpectral.HomogeneousPW.LocalHarnack
public import Cantor.InverseSpectral.HomogeneousPW.DenjoyPerron
public import Cantor.InverseSpectral.HomogeneousPW.CriticalGapAllocation

/-! # Uniform Harnack comparison inside the actual bounded Denjoy domain

The fixed model is a bounded rectangle, so the proof applies to genuine
bounded-domain Perron solutions. The actual critical gap supplies its real
width; an explicit outer radius contains the entire rectangle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology BigOperators

def gapBox (c d : ℝ) : Set ℂ := {z | |z.re-c|<d ∧ |z.im|<2*d}

theorem exists_box_harnack_constant {r : ℝ} (hr : 0≤r) (hrone : r<1) :
    ∃C : ℝ,0<C ∧ ∀ (c d : ℝ),0<d → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (gapBox c d) → (∀z∈gapBox c d,0≤u z) →
      ∀z∈closedBall (c:ℂ) (d*r),u ((c:ℂ)+(d:ℂ)*I)≤C*u z := by
  let U : Set ℂ := {z | z.re∈Ioo (-1) 1 ∧ z.im∈Ioo (-2) 2}
  let K : Set ℂ := closedBall 0 r∪{I}
  have hUo : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.reCLM.toLinearMap |>.inter
      ((convex_Ioo (-2:ℝ) 2).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
  have hKc : IsCompact K := (isCompact_closedBall 0 r).union isCompact_singleton
  have hKU : K⊆U := by
    intro z hz
    rcases hz with hz|hz
    · have hnorm : ‖z‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hz
      have hre := (abs_re_le_norm z).trans hnorm
      have him := (abs_im_le_norm z).trans hnorm
      exact ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,
        ⟨by linarith [(abs_le.mp him).1],by linarith [(abs_le.mp him).2]⟩⟩
    · rcases mem_singleton_iff.mp hz with rfl
      norm_num [U]
  obtain ⟨C,hC,hcomp⟩ := hKc.harnack_inequality hUo hUc hKU
  refine ⟨C+1,by linarith,?_⟩
  intro c d hd u hu hn z hz
  let v : ℂ→ℝ := fun w=>u ((c:ℂ)+d • w)
  have hmap (w : ℂ) (hw : w∈U) : (c:ℂ)+d • w∈gapBox c d := by
    change |((c:ℂ)+d • w).re-c|<d ∧ |((c:ℂ)+d • w).im|<2*d
    simp only [real_smul,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,zero_mul,sub_zero,
      zero_add,add_zero,add_sub_cancel_left,abs_mul,abs_of_pos hd]
    have hre := abs_lt.mpr hw.1
    have him := abs_lt.mpr hw.2
    constructor <;> nlinarith
  have hv : HarmonicOnNhd v U := fun w hw=>
    (harmonicAt_comp_const_add_smul_iff (c:ℂ) hd.ne').mpr (hu _ (hmap w hw))
  have hvn : ∀w∈U,0≤v w := fun w hw=>hn _ (hmap w hw)
  let w : ℂ := (d⁻¹:ℝ) • (z-(c:ℂ))
  have hwK : w∈K := by
    left
    rw [mem_closedBall,dist_zero_right]
    dsimp [w]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos hd]
    exact (inv_mul_le_iff₀ hd).mpr (mem_closedBall_iff_norm.mp hz)
  have hval := hcomp v hv hvn I (Or.inr (mem_singleton I)) w hwK
  have hwz : (c:ℂ)+d • w=z := by dsimp [w];push_cast;field_simp;ring
  have hnonz : 0≤u z := by rw [←hwz];exact hvn w (hKU hwK)
  change u ((c:ℂ)+d • I)≤C*u ((c:ℂ)+d • w) at hval
  rw [hwz] at hval
  simpa only [real_smul] using hval.trans (by nlinarith : C*u z≤(C+1)*u z)

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem critical_gapBox_subset_boundedDenjoyDomain (j : Fin N) {R : ℝ}
    (hR : |D.criticalRoot j|+3*D.criticalRadius j<R) :
    gapBox (D.criticalRoot j) (D.criticalRadius j)⊆D.boundedDenjoyDomain R := by
  intro z hz
  have hre : |z.re|≤|z.re-D.criticalRoot j|+|D.criticalRoot j| := by
    simpa only [sub_add_cancel] using abs_add_le (z.re-D.criticalRoot j) (D.criticalRoot j)
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  refine ⟨mem_ball.mpr (by rw [dist_zero_right];linarith [hz.1,hz.2]),?_⟩
  intro hK
  have hinner : z.re∈Ioo (D.criticalRoot j-D.criticalRadius j) (D.criticalRoot j+D.criticalRadius j) :=
    ⟨by linarith [(abs_lt.mp hz.1).1],by linarith [(abs_lt.mp hz.1).2]⟩
  have hgap := D.criticalInner_subset_gap j hinner
  exact hK.2.2 (mem_iUnion.mpr ⟨j,hgap⟩)

theorem exists_boundedDenjoy_harnack_constant :
    ∃C : ℝ,0<C ∧ ∀ (R : ℝ) (A : Set ℝ) (j : Fin N),
      |D.criticalRoot j|+3*D.criticalRadius j<R →
      ∀z∈closedBall (D.criticalRoot j:ℂ) (D.criticalRadius j/2),
        D.boundedDenjoyPerron R A ((D.criticalRoot j:ℂ)+(D.criticalRadius j:ℂ)*I)≤
          C*D.boundedDenjoyPerron R A z := by
  obtain ⟨C,hC,hcomp⟩ := exists_box_harnack_constant (r:=1/2) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro R A j hR z hz
  have hsub := D.critical_gapBox_subset_boundedDenjoyDomain j hR
  exact hcomp _ _ (D.criticalRadius_pos j) _ ((D.boundedDenjoyPerron_harmonic R A).mono hsub)
    (fun w hw=>D.boundedDenjoyPerron_nonneg R A (subset_closure (hsub hw))) z
    (by simpa only [div_eq_mul_inv,one_mul] using hz)

#print axioms Cantor.InverseSpectral.HomogeneousPW.exists_box_harnack_constant
#print axioms critical_gapBox_subset_boundedDenjoyDomain
#print axioms exists_boundedDenjoy_harnack_constant

end Cantor.InverseSpectral.Realization.FiniteGapData
