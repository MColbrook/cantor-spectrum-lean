module

public import Cantor.Operators.MaximalDomain
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The actual H² graph for classical L² functions and L² derivatives

This removes compact support from the classical graph lemma. Products with
Schwartz tests are integrable by the actual L² Hölder inequality, so two
whole-line integrations by parts apply. This is the graph bridge needed for
exponentially decaying Green-integral solutions.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Cantor.Operators
open scoped SchwartzMap Laplacian BoundedContinuousFunction

theorem integral_test_mul_second_derivative_L2 {f g h : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (phi : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, phi x*h x) = ∫ x : ℝ, deriv (deriv (phi : ℝ → ℂ)) x*f x := by
  have hs (psi : 𝓢(ℝ,ℂ)) : MemLp (psi : ℝ → ℂ) 2 volume :=
    (Lp.memLp (psi.toLp 2 volume)).ae_eq (psi.coeFn_toLp 2 volume)
  have hi {a b : ℝ → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) : Integrable (a*b) volume :=
    memLp_one_iff_integrable.mp (ha.mul hb : MemLp (a*b) 1 volume)
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := (phi : ℝ → ℂ)) (u' := fun x => deriv (phi : ℝ → ℂ) x) (v := g) (v' := h)
    (fun x _ => phi.hasDerivAt x) (fun x _ => hdg x)
    (hi (hs phi) hh) (hi (hs (SchwartzMap.derivCLM ℂ ℂ phi)) hg) (hi (hs phi) hg)
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => deriv (phi : ℝ → ℂ) x) (u' := fun x => deriv (deriv (phi : ℝ → ℂ)) x)
    (v := f) (v' := g)
    (fun x _ => (SchwartzMap.derivCLM ℂ ℂ phi).hasDerivAt x) (fun x _ => hdf x)
    (hi (hs (SchwartzMap.derivCLM ℂ ℂ phi)) hg)
    (hi (hs (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ phi))) hf)
    (hi (hs (SchwartzMap.derivCLM ℂ ℂ phi)) hf)
  rw [h2] at h1
  simpa only [neg_neg] using h1

theorem classical_L2_laplacian_distribution {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (fL gL hL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) (hgae : gL =ᵐ[volume] g)
    (hhae : hL =ᵐ[volume] h) : Δ (toDistribution ℝ fL)=toDistribution ℝ hL := by
  have hf : MemLp f 2 volume := (Lp.memLp fL).ae_eq hfae
  have hg : MemLp g 2 volume := (Lp.memLp gL).ae_eq hgae
  have hh : MemLp h 2 volume := (Lp.memLp hL).ae_eq hhae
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
      (integral_test_mul_second_derivative_L2 hf hg hh hdf hdg phi).symm
    _ = ∫ x : ℝ, phi x*hL x := by
      apply integral_congr_ae
      filter_upwards [hhae] with x hx
      rw [hx]

theorem classical_L2_schrodinger_graph (V : ℝ →ᵇ ℝ) {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (fL gL hL : L2Space ℝ) (hfae : fL =ᵐ[volume] f) (hgae : gL =ᵐ[volume] g)
    (hhae : hL =ᵐ[volume] h) :
    ∃ hf : fL ∈ (schrodinger V).domain, schrodinger V ⟨fL,hf⟩ = -hL+potentialOp V fL := by
  apply (schrodinger_graph_iff ℝ V fL (-hL+potentialOp V fL)).mpr
  rw [map_add,map_neg,classical_L2_laplacian_distribution hdf hdg fL gL hL hfae hgae hhae]

#print axioms integral_test_mul_second_derivative_L2
#print axioms classical_L2_laplacian_distribution
#print axioms classical_L2_schrodinger_graph

end Cantor.ThinSpectrum
