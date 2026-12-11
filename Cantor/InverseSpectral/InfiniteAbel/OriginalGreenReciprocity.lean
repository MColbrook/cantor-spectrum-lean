module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenHarmonic
public import Cantor.Operators.FiniteDenjoyGreenLowerRay
public import Cantor.Operators.FinitePoleMartinBound

/-! # Genuine original Green reciprocity and the actual Martin bound

The real poles are eventually in every finite prefix domain. Thus the
actual finite Green kernels converge to the constructed original kernel.
Their proved reciprocity and fixed-pole Martin estimate pass to the true
limits. The negative-pole free-ray lower bound also survives unchanged.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

include ha hb hE hmin hU hk hden

theorem tendsto_finiteDenjoyGreen_original {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (z : ℂ) :
    Tendsto (fun n => (D n).finiteDenjoyGreen p z) atTop (𝓝 (originalDenjoyGreen D p z)) := by
  have heq : (fun n => originalGreenStage D p n z) =ᶠ[atTop] (fun n => (D n).finiteDenjoyGreen p z) := by
    filter_upwards [eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hp] with n hn
    exact ite_eq_left hn
  exact (tendsto_congr' heq).mp (tendsto_originalGreenStages enum D labels ha hb hE hmin hk hden p z)

theorem originalDenjoyGreen_symm {p q : ℝ}
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (hq : (q : ℂ) ∈ (realCarrier E)ᶜ) :
    originalDenjoyGreen D p (q : ℂ) = originalDenjoyGreen D q (p : ℂ) := by
  have heq : (fun n => (D n).finiteDenjoyGreen p (q : ℂ)) =ᶠ[atTop]
      (fun n => (D n).finiteDenjoyGreen q (p : ℂ)) := by
    filter_upwards [eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hp,
      eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hq] with n hpn hqn
    exact (D n).finiteDenjoyGreen_symm hpn hqn
  exact tendsto_nhds_unique ((tendsto_congr' heq).mp
    (tendsto_finiteDenjoyGreen_original enum D labels ha hb hE hmin hU hk hden hp (q : ℂ)))
    (tendsto_finiteDenjoyGreen_original enum D labels ha hb hE hmin hU hk hden hq (p : ℂ))

theorem rayGreen_zero_le_originalDenjoyGreen {p : ℝ} (hp : p < 0) {z : ℂ} (hz : z ≠ (p : ℂ)) :
    rayGreen 0 p z ≤ originalDenjoyGreen D p z := by
  have hpΩ : (p : ℂ) ∈ (realCarrier E)ᶜ := fun h => hp.not_ge (hmin.2 h.2)
  exact ge_of_tendsto (tendsto_finiteDenjoyGreen_original enum D labels ha hb hE hmin hU hk hden hpΩ z)
    (Eventually.of_forall (fun n => (D n).rayGreen_zero_le_finiteDenjoyGreen hp hz))

theorem originalGreen_negative_one_le_four_martin {G x : ℝ}
    (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
    (hx : (x : ℂ) ∈ (realCarrier E)ᶜ) (hx0 : 0 ≤ x) :
    originalDenjoyGreen D (-1) (x : ℂ) ≤ 4 * infiniteMartin D (x : ℂ) := by
  have hpΩ : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := fun h => by have h0 := hmin.2 h.2; norm_num at h0
  apply le_of_tendsto_of_tendsto
    (tendsto_finiteDenjoyGreen_original enum D labels ha hb hE hmin hU hk hden hpΩ (x : ℂ))
    ((tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG (x : ℂ)).const_mul 4)
  filter_upwards [eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hx] with n hn
  exact (D n).finiteDenjoyGreen_negative_one_le_four_martin hx0 hn

#print axioms tendsto_finiteDenjoyGreen_original
#print axioms originalDenjoyGreen_symm
#print axioms rayGreen_zero_le_originalDenjoyGreen
#print axioms originalGreen_negative_one_le_four_martin

end Cantor.InverseSpectral.InfiniteAbel
