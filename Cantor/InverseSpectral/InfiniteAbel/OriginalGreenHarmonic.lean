module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenBounds

/-! # Genuine harmonicity of the constructed original Denjoy Green kernel

Every original interior point and the real pole eventually lie in the
actual finite Denjoy domains. Local balls avoid the pole. Canonical
monotone harmonic exhaustion then proves harmonicity of the genuine
bounded supremum, with no supplied Green function or harmonic-limit oracle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include ha hb hE hmin hU

theorem eventually_real_pole_mem_prefix_domain {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    ∀ᶠ n in atTop, (p : ℂ) ∈ (D n).unboundedDenjoyDomain := by
  obtain ⟨r, hr, _, n0, hn0⟩ := exists_labeled_prefix_domain_neighborhood enum D labels ha hb hE hmin hU hp
  filter_upwards [eventually_ge_atTop n0] with n hn
  exact hn0 n hn (mem_ball_self (by positivity))

theorem locally_eventually_harmonic_originalGreenStage {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    ∀ z ∈ (realCarrier E)ᶜ \ {(p : ℂ)}, ∃ r > 0,
      ball z r ⊆ (realCarrier E)ᶜ \ {(p : ℂ)} ∧
        ∃ n0 : ℕ, ∀ n, HarmonicOnNhd (originalGreenStage D p (n+n0)) (ball z r) := by
  classical
  intro z hz
  obtain ⟨r, hr, hsub, n0, hn0⟩ := exists_labeled_prefix_domain_neighborhood enum D labels ha hb hE hmin hU hz.1
  have hopen : IsOpen ((realCarrier E)ᶜ \ {(p : ℂ)}) :=
    (isClosed_realCarrier hE).isOpen_compl.sdiff isClosed_singleton
  obtain ⟨rho, hrho, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  let R : ℝ := min (2*r) rho
  have hR : 0 < R := lt_min (by positivity) hrho
  have hsmall : ball z R ⊆ ball z (2*r) := ball_subset_ball (min_le_left _ _)
  have hΩ : ball z R ⊆ (realCarrier E)ᶜ \ {(p : ℂ)} :=
    (ball_subset_ball (min_le_right _ _)).trans hball
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp
    (eventually_real_pole_mem_prefix_domain enum D labels ha hb hE hmin hU hp)
  let L : ℕ := max n0 m0
  refine ⟨R, hR, hΩ, L, fun n => ?_⟩
  have hindex : n0 ≤ n+L := (le_max_left _ _).trans (Nat.le_add_left L n)
  have hindex' : m0 ≤ n+L := (le_max_right _ _).trans (Nat.le_add_left L n)
  have hpN := hm0 (n+L) hindex'
  have hfinite : HarmonicOnNhd ((D (n+L)).finiteDenjoyGreen p) (ball z R) :=
    ((D (n+L)).harmonicOnNhd_finiteDenjoyGreen hpN).mono
      (fun w hw => ⟨hn0 (n+L) hindex (hsmall hw), (hΩ hw).2⟩)
  have heq : originalGreenStage D p (n+L) = (D (n+L)).finiteDenjoyGreen p := by
    funext w
    exact ite_eq_left hpN
  rw [heq]
  exact hfinite

theorem harmonicOnNhd_originalDenjoyGreen {kappa p : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    HarmonicOnNhd (originalDenjoyGreen D p) ((realCarrier E)ᶜ \ {(p : ℂ)}) :=
  harmonicOnNhd_ciSup_of_monotone_exhaustion
    (fun z _ => monotone_originalGreenStage enum D labels ha hb p z)
    (fun z _ => originalGreen_range_bddAbove enum D labels ha hb hE hmin hk hden p z)
    (locally_eventually_harmonic_originalGreenStage enum D labels ha hb hE hmin hU hp)

#print axioms eventually_real_pole_mem_prefix_domain
#print axioms locally_eventually_harmonic_originalGreenStage
#print axioms harmonicOnNhd_originalDenjoyGreen

end Cantor.InverseSpectral.InfiniteAbel
