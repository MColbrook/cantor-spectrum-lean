module

public import Cantor.Operators.FreeSelfAdjoint
public import Mathlib.Topology.Sequences

/-!
# Schwartz functions are a core for the actual H² Schrödinger operator

Mathlib's actual Schwartz-to-L² density and Fourier multiplier compatibility
are reused. The bounded inverse Bessel operator regularizes the approximating
Schwartz functions and controls both the actual L² value and Laplacian value.
Thus the claim concerns the full graph topology, not merely ambient L² density.
The Fourier normalization factor (2π)² is retained throughout.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TemperedDistribution Filter Set
open scoped SchwartzMap Laplacian BoundedContinuousFunction Topology ENNReal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual inverse Bessel Fourier multiplier on Schwartz functions. -/
def schwartzInverseBessel (phi : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    (fun x => (inverseBesselSymbol E x : ℂ)) phi

theorem inverseBessel_schwartz (phi : 𝓢(E,ℂ)) :
    inverseBessel E (phi.toLp 2 volume) = (schwartzInverseBessel E phi).toLp 2 volume := by
  apply toDistribution_injective E
  rw [inverseBessel_toDistribution]
  change besselPotential E ℂ (-2) (Lp.toTemperedDistribution (phi.toLp 2 volume)) =
    Lp.toTemperedDistribution ((schwartzInverseBessel E phi).toLp 2 volume)
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  have h := fourierMultiplierCLM_toTemperedDistributionCLM_eq (inverseBesselSymbol_growth E) phi
  simpa only [besselPotential, show (-2:ℝ)/2 = -1 by norm_num,
    inverseBesselSymbol_apply, schwartzInverseBessel] using h

/-- Every actual H²-domain vector admits Schwartz approximants converging
both in L² and after applying the genuine Schrödinger operator. -/
theorem exists_schwartz_graph_approximation (V : E →ᵇ ℝ)
    (f : (schrodinger V).domain) :
    ∃ phi : ℕ → 𝓢(E,ℂ),
      Tendsto (fun n => (phi n).toLp 2 volume) atTop (𝓝 (f:L2Space E)) ∧
      Tendsto (fun n => schrodinger V
        ⟨(phi n).toLp 2 volume,schwartz_mem_h2Domain E (phi n)⟩)
        atTop (𝓝 (schrodinger V f)) := by
  let g : L2Space E := besselSource E ⟨f.1,f.2⟩
  have hdense : DenseRange (fun phi : 𝓢(E,ℂ) => phi.toLp 2 (volume:Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  obtain ⟨s,hsrange,hs⟩ := mem_closure_iff_seq_limit.mp (hdense g)
  choose source hsource using hsrange
  have hs' : Tendsto (fun n => (source n).toLp 2 volume) atTop (𝓝 g) := by
    simpa only [hsource] using hs
  have hreg : Tendsto (fun n => inverseBessel E ((source n).toLp 2 volume))
      atTop (𝓝 (inverseBessel E g)) :=
    (inverseBessel E).continuous.continuousAt.tendsto.comp hs'
  have hact := ((hs'.sub hreg).const_smul ((2*Real.pi)^2)).add
    ((potentialOp V).continuous.continuousAt.tendsto.comp hreg)
  refine ⟨fun n => schwartzInverseBessel E (source n),?_,?_⟩
  · simpa only [Function.comp_apply,inverseBessel_schwartz, g,
      inverseBessel_besselSource] using hreg
  · have hterm (n : ℕ) : schrodinger V
        ⟨(schwartzInverseBessel E (source n)).toLp 2 volume,
          schwartz_mem_h2Domain E (schwartzInverseBessel E (source n))⟩ =
        (2*Real.pi)^2 • ((source n).toLp 2 volume -
          inverseBessel E ((source n).toLp 2 volume)) +
          potentialOp V (inverseBessel E ((source n).toLp 2 volume)) := by
      have hsub :
          (⟨(schwartzInverseBessel E (source n)).toLp 2 volume,
              schwartz_mem_h2Domain E (schwartzInverseBessel E (source n))⟩ :
            (schrodinger V).domain) =
          ⟨inverseBessel E ((source n).toLp 2 volume),
            inverseBessel_mem_h2 E ((source n).toLp 2 volume)⟩ := by
        apply Subtype.ext
        exact (inverseBessel_schwartz E (source n)).symm
      rw [hsub]
      change negativeLaplacian E
          ⟨inverseBessel E ((source n).toLp 2 volume),_⟩ +
          potentialOp V (inverseBessel E ((source n).toLp 2 volume)) = _
      rw [negativeLaplacian_inverseBessel]
    have hlimit : schrodinger V f =
        (2*Real.pi)^2 • (g-inverseBessel E g) +
          potentialOp V (inverseBessel E g) := by
      rw [show inverseBessel E g = f.1 from inverseBessel_besselSource E ⟨f.1,f.2⟩]
      change negativeLaplacian E ⟨f.1,f.2⟩ + potentialOp V f.1 = _
      rw [negativeLaplacian_besselSource]
    simpa only [Function.comp_apply,← hterm, ← hlimit] using hact

end Cantor.Operators

#print axioms Cantor.Operators.inverseBessel_schwartz
#print axioms Cantor.Operators.exists_schwartz_graph_approximation
