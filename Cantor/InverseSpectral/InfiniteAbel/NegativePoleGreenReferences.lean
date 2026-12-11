module

public import Cantor.InverseSpectral.InfiniteAbel.NegativePoleGreenMaxima
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenReflection
public import Cantor.InverseSpectral.InfiniteAbel.ReflectedRealCritical

/-! # Constructed actual Green-critical reference points and their true budget

Actual positivity, endpoint vanishing and continuity construct a maximum
of G(-1,x) in each original gap. Genuine reflection symmetry upgrades
the real derivative zero to the full planar Frechet derivative zero.
The actual Green-to-Martin estimate bounds each chosen critical value
by four times the separately constructed Martin critical height.
Uniqueness and simplicity of Green critical points remain unclaimed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators ComplexConjugate

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem exists_actual_negative_pole_green_critical (j : ℕ) :
    ∃ c ∈ Ioo (enum j).left (enum j).right,
      0 < originalDenjoyGreen D (-1) (c : ℂ) ∧
      (∀ x ∈ Icc (enum j).left (enum j).right,
        originalDenjoyGreen D (-1) (x : ℂ) ≤ originalDenjoyGreen D (-1) (c : ℂ)) ∧
      fderiv ℝ (originalDenjoyGreen D (-1)) (c : ℂ) = 0 := by
  obtain ⟨c, hc, hp, hm, hd⟩ := exists_originalGreen_gap_maximum enum D labels ha hb hE hmin hU hk hk1 hden j
  refine ⟨c, hc, hp, hm, ?_⟩
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hpΩ : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hcΩ : (c : ℂ) ∈ (realCarrier E)ᶜ := fun h => (enum j).not_mem hc h.2
  have hne : (c : ℂ) ≠ ((-1 : ℝ) : ℂ) := by
    intro heq
    have hr := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hr
    have h0 := (hmin.2 (enum j).left_mem).trans hc.1.le
    linarith
  have hGh := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hpΩ _ ⟨hcΩ, hne⟩
  exact fderiv_eq_zero_of_reflected_real_deriv (hGh.1.differentiableAt (by norm_num))
    (originalGreen_negative_one_conj enum D labels ha hb hE hmin hU hk hk1 hden) hd

def negativePoleGreenReference (j : ℕ) : ℝ :=
  Classical.choose (exists_actual_negative_pole_green_critical enum D labels ha hb hE hmin hU hk hk1 hden j)

theorem negativePoleGreenReference_spec (j : ℕ) :
    negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j ∈ Ioo (enum j).left (enum j).right ∧
      0 < originalDenjoyGreen D (-1) (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ) ∧
      (∀ x ∈ Icc (enum j).left (enum j).right,
        originalDenjoyGreen D (-1) (x : ℂ) ≤
          originalDenjoyGreen D (-1) (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ)) ∧
      fderiv ℝ (originalDenjoyGreen D (-1))
        (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ) = 0 :=
  Classical.choose_spec (exists_actual_negative_pole_green_critical enum D labels ha hb hE hmin hU hk hk1 hden j)

theorem summable_actual_green_critical_values {G : ℝ}
    (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
    {s : ℕ → ℕ} (hs : StrictMono s) {c : ℕ → ℝ}
    (hroot : ∀ j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) :
    Summable (fun j => originalDenjoyGreen D (-1)
      (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ)) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hsum := ((summable_actual_limiting_slit_heights enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot).1).mul_left 4
  apply Summable.of_nonneg_of_le
    (fun j => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 (-1) _) ?_ hsum
  intro j
  let x := negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j
  have hx := (negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden j).1
  have hxΩ : (x : ℂ) ∈ (realCarrier E)ᶜ := fun h => (enum j).not_mem hx h.2
  have hx0 : 0 ≤ x := (hmin.2 (enum j).left_mem).trans hx.1.le
  exact (originalGreen_negative_one_le_four_martin enum D labels ha hb hE hmin hU hk hden0 hG hxΩ hx0).trans
    (mul_le_mul_of_nonneg_left
      (infiniteMartin_gap_le_criticalLimit enum D labels ha hb hG hE hmin hU hk hk1 hden hs hroot j
        (Ioo_subset_Icc_self hx)) (by norm_num))

#print axioms exists_actual_negative_pole_green_critical
#print axioms negativePoleGreenReference_spec
#print axioms summable_actual_green_critical_values

end Cantor.InverseSpectral.InfiniteAbel
