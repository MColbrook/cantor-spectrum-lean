module

public import Cantor.Operators.WeakGraph
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Actual H² graphs from classical C² functions and their L² second derivatives

No global L² hypothesis on the first derivative is needed. Two integrations
by parts are first proved for compactly supported Schwartz tests, whose
products with all continuous classical derivatives are integrable. Mathlib's
proved density of those tests identifies the full tempered distributions.

The compact-test IBP adapts Cantor.ThinSpectrum.ClassicalGraph, written by
the separate interval_merging AI agent; the density theorem and IBP theorem
are attributed Mathlib proofs, Apache-2.0, at the exact pinned revision.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory
open scoped SchwartzMap Laplacian BoundedContinuousFunction

theorem integral_compact_test_mul_second_derivative {f g h : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (phi : 𝓢(ℝ,ℂ)) (hphi : HasCompactSupport (phi : ℝ → ℂ)) :
    (∫ x : ℝ, phi x*h x) = ∫ x : ℝ, deriv (deriv (phi : ℝ → ℂ)) x*f x := by
  have hphid : HasCompactSupport (deriv (phi : ℝ → ℂ)) := hphi.deriv
  have hphidd : HasCompactSupport (deriv (deriv (phi : ℝ → ℂ))) := hphid.deriv
  have hphidc : Continuous (fun x => deriv (phi : ℝ → ℂ) x) :=
    (SchwartzMap.derivCLM ℂ ℂ phi).continuous
  have hphiddc : Continuous (fun x => deriv (deriv (phi : ℝ → ℂ)) x) :=
    (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ phi)).continuous
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := (phi : ℝ → ℂ)) (u' := fun x => deriv (phi : ℝ → ℂ) x) (v := g) (v' := h)
    (fun x _ => phi.hasDerivAt x) (fun x _ => hdg x)
    ((phi.continuous.mul hhc).integrable_of_hasCompactSupport hphi.mul_right)
    ((hphidc.mul hgc).integrable_of_hasCompactSupport hphid.mul_right)
    ((phi.continuous.mul hgc).integrable_of_hasCompactSupport hphi.mul_right)
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => deriv (phi : ℝ → ℂ) x) (u' := fun x => deriv (deriv (phi : ℝ → ℂ)) x)
    (v := f) (v' := g)
    (fun x _ => (SchwartzMap.derivCLM ℂ ℂ phi).hasDerivAt x) (fun x _ => hdf x)
    ((hphidc.mul hgc).integrable_of_hasCompactSupport hphid.mul_right)
    ((hphiddc.mul hfc).integrable_of_hasCompactSupport hphidd.mul_right)
    ((hphidc.mul hfc).integrable_of_hasCompactSupport hphid.mul_right)
  rw [h2] at h1
  simpa only [neg_neg] using h1

theorem classical_laplacian_distribution_of_L2_second {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (hhc : Continuous h) (fL hL : L2Space ℝ)
    (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    Δ (toDistribution ℝ fL) = toDistribution ℝ hL := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hdf x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  have hcompact : ∀ phi : 𝓢(ℝ,ℂ), HasCompactSupport (phi : ℝ → ℂ) →
      (Δ (toDistribution ℝ fL)) phi = toDistribution ℝ hL phi := by
    intro phi hphi
    rw [TemperedDistribution.laplacian_apply_apply]
    rw [toDistribution_apply_eq_integral, toDistribution_apply_eq_integral]
    have htest : ∀ x : ℝ, (Δ phi) x = deriv (deriv (phi : ℝ → ℂ)) x := by
      intro x
      rw [SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        iteratedDeriv_succ, iteratedDeriv_one]
    calc
      (∫ x : ℝ, (Δ phi) x*fL x) = ∫ x : ℝ, deriv (deriv (phi : ℝ → ℂ)) x*f x := by
        apply integral_congr_ae
        filter_upwards [hfae] with x hx
        rw [hx, htest]
      _ = ∫ x : ℝ, phi x*h x :=
        (integral_compact_test_mul_second_derivative hfc hgc hhc hdf hdg phi hphi).symm
      _ = ∫ x : ℝ, phi x*hL x := by
        apply integral_congr_ae
        filter_upwards [hhae] with x hx
        rw [hx]
  have hall : ∀ phi : 𝓢(ℝ,ℂ),
      (Δ (toDistribution ℝ fL)) phi = toDistribution ℝ hL phi :=
    (SchwartzMap.dense_hasCompactSupport (E := ℝ) (F := ℂ)).induction hcompact
      (isClosed_eq (Δ (toDistribution ℝ fL)).continuous (toDistribution ℝ hL).continuous)
  ext phi
  exact hall phi

theorem classical_freeLaplacian_graph_of_L2_second {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (hhc : Continuous h) (fL hL : L2Space ℝ)
    (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    ∃ hf : fL ∈ (freeLaplacian ℝ).domain, freeLaplacian ℝ ⟨fL,hf⟩ = -hL := by
  apply (freeLaplacian_graph_iff ℝ fL (-hL)).mpr
  rw [map_neg, classical_laplacian_distribution_of_L2_second hdf hdg hhc fL hL hfae hhae]

theorem classical_schrodinger_graph_of_L2_second (V : ℝ →ᵇ ℝ) {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (hhc : Continuous h) (fL hL : L2Space ℝ)
    (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    ∃ hf : fL ∈ (schrodinger V).domain,
      schrodinger V ⟨fL,hf⟩ = -hL + potentialOp V fL := by
  apply (schrodinger_graph_iff ℝ V fL (-hL + potentialOp V fL)).mpr
  rw [map_add, map_neg,
    classical_laplacian_distribution_of_L2_second hdf hdg hhc fL hL hfae hhae]

end Cantor.Operators

#print axioms Cantor.Operators.classical_laplacian_distribution_of_L2_second
#print axioms Cantor.Operators.classical_freeLaplacian_graph_of_L2_second
#print axioms Cantor.Operators.classical_schrodinger_graph_of_L2_second
