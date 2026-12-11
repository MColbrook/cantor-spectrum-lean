module

public import Cantor.InverseSpectral.Realization.SpectralNegativeNormalization
public import Cantor.InverseSpectral.Realization.GapExhaustion

/-! # Actual normalized quadrant map constructed from the original gaps

This theorem takes only the original set's actual homogeneous spectral-set
data and summable complementary-gap widths. It constructs the critical
divisors and actual holomorphic, injective spectral map with its exact
physical differential and negative-ray square-root normalization. Finite
data, enumeration, subsequences, normal limits and normalization constants
are constructed internally, not passed as hypotheses.

The conclusion deliberately does not assert the remaining zero boundary
value, infinite comb image, height summability, or Abel inversion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped BigOperators Topology

def spectralCriticalDifferential {E : Set ℝ} (c : ComplementaryGap E→ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.log z/2+∑'g : ComplementaryGap E,
    (Complex.log (z-(c g : ℂ))-
      (Complex.log (z-(g.left : ℂ))+Complex.log (z-(g.right : ℂ)))/2))/2

theorem exists_actual_normalized_spectral_map {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hmin : IsLeast E 0)
    {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ∃c : ComplementaryGap E→ℝ, ∃F : ℂ→ℂ,
      (∀g, c g∈Icc g.left g.right) ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, HasDerivAt (F ∘ spectralPrincipalRoot)
        (spectralCriticalDifferential c z) z) ∧
      InjOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, 0<(F (spectralPrincipalRoot z)).re ∧ 0<(F (spectralPrincipalRoot z)).im) ∧
      (∀w∈upperHalfPlaneSet, ‖F w-w‖≤(∑'g : ComplementaryGap E, g.width)/(2*w.im)) ∧
      (∀y : ℝ, 0<y → (F ((y:ℂ)*I)).re=0) ∧
      (∀y : ℝ, 0<y →
        ‖(F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)-(y:ℂ)*I‖≤
          (∑'g : ComplementaryGap E, g.width)/(2*y)) ∧
      Tendsto (fun y : ℝ => (F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)/((y:ℂ)*I))
        atTop (𝓝 1) := by
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hlim⟩ :=
    exists_actual_gap_critical_subsequence hmin hkappa hden
  have hsum : Summable (fun j => (enum j).right-(enum j).left) :=
    hgap.comp_injective enum.injective
  obtain ⟨t,F,ht,hF,hconv,hθconv,hder,hinj,hquad,hbound,haxis,hnorm⟩ :=
    exists_actual_infiniteSpectralMap_limit D labels (fun j => (enum j).left)
      (fun j => (enum j).right) c ha hb hsum hc s hs hlim
  let cActual : ComplementaryGap E→ℝ := fun g => c (enum.symm g)
  have hprod (z : ℂ) :
      infiniteCriticalDifferential (fun j => (enum j).left) (fun j => (enum j).right) c z=
        spectralCriticalDifferential cActual z := by
    have heq := enum.tsum_eq (fun g => (Complex.log (z-(cActual g : ℂ))-
      (Complex.log (z-(g.left : ℂ))+Complex.log (z-(g.right : ℂ)))/2))
    simp only [cActual,Equiv.symm_apply_apply] at heq
    unfold infiniteCriticalDifferential spectralCriticalDifferential
    rw [heq]
  have hmass : (∑'j : ℕ, ((enum j).right-(enum j).left))=
      ∑'g : ComplementaryGap E, g.width := enum.tsum_eq (fun g => g.width)
  have hbound' : ∀w∈upperHalfPlaneSet,
      ‖F w-w‖≤(∑'g : ComplementaryGap E, g.width)/(2*w.im) := by
    simpa only [hmass] using hbound
  refine ⟨cActual,F,?_,hF,?_,hinj,hquad,hbound',haxis,?_,
    tendsto_spectralPullback_negative_div_sqrt hbound'⟩
  · intro g
    simpa only [cActual,Equiv.apply_symm_apply] using hc (enum.symm g)
  · intro z hz
    rw [← hprod z]
    exact hder z hz
  · intro y hy
    exact norm_spectralPullback_negative_sub_sqrt hbound' hy

#print axioms exists_actual_normalized_spectral_map

end Cantor.InverseSpectral.Realization
