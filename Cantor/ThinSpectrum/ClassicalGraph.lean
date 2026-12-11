module

public import Cantor.Operators.MaximalDomain
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Classical compact C² functions belong to the actual continuum graph

Two integrations by parts identify the distributional Laplacian of a compactly
supported classical C² function with its actual second derivative. The checked
maximal-domain characterization then gives membership in the genuine H² domain
and the ordinary -f''+Vf operator action. No C∞ regularity of V is required.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators
open scoped SchwartzMap Laplacian BoundedContinuousFunction

theorem integral_test_mul_second_derivative {f g h : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hfcompact : HasCompactSupport f)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (phi : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, phi x*h x) = ∫ x : ℝ, deriv (deriv (phi : ℝ → ℂ)) x*f x := by
  have hgderiv : g=deriv f := funext fun x => (hdf x).deriv.symm
  have hhderiv : h=deriv g := funext fun x => (hdg x).deriv.symm
  have hgcompact : HasCompactSupport g := by rw [hgderiv]; exact hfcompact.deriv
  have hhcompact : HasCompactSupport h := by rw [hhderiv]; exact hgcompact.deriv
  have hphidc : Continuous (fun x => deriv (phi : ℝ → ℂ) x) :=
    (SchwartzMap.derivCLM ℂ ℂ phi).continuous
  have hphiddc : Continuous (fun x => deriv (deriv (phi : ℝ → ℂ)) x) :=
    (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ phi)).continuous
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := (phi : ℝ → ℂ)) (u' := fun x => deriv (phi : ℝ → ℂ) x) (v := g) (v' := h)
    (fun x _ => phi.hasDerivAt x) (fun x _ => hdg x)
    ((phi.continuous.mul hhc).integrable_of_hasCompactSupport hhcompact.mul_left)
    ((hphidc.mul hgc).integrable_of_hasCompactSupport hgcompact.mul_left)
    ((phi.continuous.mul hgc).integrable_of_hasCompactSupport hgcompact.mul_left)
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => deriv (phi : ℝ → ℂ) x) (u' := fun x => deriv (deriv (phi : ℝ → ℂ)) x)
    (v := f) (v' := g)
    (fun x _ => (SchwartzMap.derivCLM ℂ ℂ phi).hasDerivAt x) (fun x _ => hdf x)
    ((hphidc.mul hgc).integrable_of_hasCompactSupport hgcompact.mul_left)
    ((hphiddc.mul hfc).integrable_of_hasCompactSupport hfcompact.mul_left)
    ((hphidc.mul hfc).integrable_of_hasCompactSupport hfcompact.mul_left)
  rw [h2] at h1
  simpa only [neg_neg] using h1

theorem classical_compact_laplacian_distribution {f g h : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hfcompact : HasCompactSupport f)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (fL hL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    Δ (toDistribution ℝ fL)=toDistribution ℝ hL := by
  ext phi
  rw [TemperedDistribution.laplacian_apply_apply]
  change Lp.toTemperedDistribution fL (Δ phi)=Lp.toTemperedDistribution hL phi
  rw [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]
  have htest : ∀ x : ℝ, (Δ phi) x=deriv (deriv (phi : ℝ → ℂ)) x := by
    intro x
    rw [SchwartzMap.laplacian_apply,InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      iteratedDeriv_succ,iteratedDeriv_one]
  calc
    (∫ x : ℝ, (Δ phi) x*fL x) = ∫ x : ℝ, deriv (deriv (phi : ℝ → ℂ)) x*f x := by
      apply integral_congr_ae
      filter_upwards [hfae] with x hx
      rw [hx,htest]
    _ = ∫ x : ℝ, phi x*h x :=
      (integral_test_mul_second_derivative hfc hgc hhc hfcompact hdf hdg phi).symm
    _ = ∫ x : ℝ, phi x*hL x := by
      apply integral_congr_ae
      filter_upwards [hhae] with x hx
      rw [hx]

/-- Actual H² membership and classical negative-Laplacian action for a compact
C² function, represented by its genuine L² equivalence class. -/
theorem classical_compact_freeLaplacian_graph {f g h : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hfcompact : HasCompactSupport f)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (fL hL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    ∃ hf : fL ∈ (freeLaplacian ℝ).domain, freeLaplacian ℝ ⟨fL,hf⟩ = -hL := by
  apply (freeLaplacian_graph_iff ℝ fL (-hL)).mpr
  rw [map_neg,classical_compact_laplacian_distribution hfc hgc hhc hfcompact hdf hdg fL hL hfae hhae]

theorem classical_compact_schrodinger_graph (V : ℝ →ᵇ ℝ) {f g h : ℝ → ℂ}
    (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (hfcompact : HasCompactSupport f)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (fL hL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) (hhae : hL =ᵐ[volume] h) :
    ∃ hf : fL ∈ (schrodinger V).domain,
      schrodinger V ⟨fL,hf⟩ = -hL+potentialOp V fL := by
  apply (schrodinger_graph_iff ℝ V fL (-hL+potentialOp V fL)).mpr
  rw [map_add,map_neg,
    classical_compact_laplacian_distribution hfc hgc hhc hfcompact hdf hdg fL hL hfae hhae]

#print axioms integral_test_mul_second_derivative
#print axioms classical_compact_laplacian_distribution
#print axioms classical_compact_freeLaplacian_graph
#print axioms classical_compact_schrodinger_graph

end Cantor.ThinSpectrum
