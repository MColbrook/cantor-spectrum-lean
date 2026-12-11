module

public import Cantor.EuclideanTensor.FiniteCoordinates
public import Cantor.AlmostPeriodic.Operations
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Actual L² dilation and the Euclidean differential scaling law

The unitary is the canonical Haar-normalized dilation, including its genuine
Jacobian factor. Schwartz graph approximation will transfer the differential
identity to the full actual H² Schrödinger graph.

Reuse: Tau Ceti contributors' proved Lp dilation, Apache-2.0, canonical pinned
commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory LineDeriv
open scoped BoundedContinuousFunction SchwartzMap Laplacian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def dilationL2Equiv (a : ℝ) (ha : 0<a) : L2Space E≃ₗᵢ[ℂ]L2Space E :=
  Measure.dilateLp volume ℂ 2 a⁻¹ (inv_pos.mpr ha)

def dilationAmplitude (a : ℝ) : ℝ := a⁻¹ ^ (-((Module.finrank ℝ E:ℝ)/2))

def dilationSchwartz (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  dilationAmplitude E a • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')) phi

@[simp] theorem dilationSchwartz_apply (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) (x : E) :
    dilationSchwartz E a ha phi x=dilationAmplitude E a • phi (a • x) := by
  simp [dilationSchwartz]

theorem dilationL2Equiv_ae (a : ℝ) (ha : 0<a) (f : L2Space E) :
    dilationL2Equiv E a ha f=ᵐ[volume]fun x=>dilationAmplitude E a • f (a • x) := by
  simpa [dilationL2Equiv,dilationAmplitude] using
    (Measure.coeFn_dilateLp (μ:=(volume:Measure E)) (𝕜:=ℂ) (inv_pos.mpr ha) f)

theorem dilationL2Equiv_schwartz (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) :
    dilationL2Equiv E a ha (phi.toLp 2 volume)=(dilationSchwartz E a ha phi).toLp 2 volume := by
  apply Lp.ext
  have h := Measure.coeFn_dilateLp_of_ae_eq (μ:=(volume:Measure E)) (𝕜:=ℂ)
    (inv_pos.mpr ha) (phi.coeFn_toLp (p:=2) (μ:=volume))
  filter_upwards [h,(dilationSchwartz E a ha phi).coeFn_toLp (p:=2) (μ:=volume)] with x hx hy
  rw [dilationSchwartz_apply] at hy
  have hx' : dilationL2Equiv E a ha (phi.toLp 2 volume) x=
      dilationAmplitude E a • phi (a • x) := by
    simpa [dilationL2Equiv,dilationAmplitude] using hx
  exact hx'.trans hy.symm

theorem lineDeriv_dilationSchwartz (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) (m : E) :
    ∂_{m} (dilationSchwartz E a ha phi)=a • dilationSchwartz E a ha (∂_{m} phi) := by
  simp [dilationSchwartz,SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    lineDerivOp_smul,lineDerivOp_left_smul,ContinuousLinearEquiv.smulLeft]
  module

theorem laplacian_dilationSchwartz (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) :
    Δ (dilationSchwartz E a ha phi)=a^2 • dilationSchwartz E a ha (Δ phi) := by
  let b := stdOrthonormalBasis ℝ E
  rw [SchwartzMap.laplacian_eq_sum b,SchwartzMap.laplacian_eq_sum b]
  simp only [lineDeriv_dilationSchwartz,lineDerivOp_smul,smul_smul,←pow_two]
  simp only [dilationSchwartz,map_sum,Finset.smul_sum]

def quadraticDilationPotential (a : ℝ) (V : E→ᵇℝ) : E→ᵇℝ :=
  a^2 • Cantor.bcfDilate a V

@[simp] theorem quadraticDilationPotential_apply (a : ℝ) (V : E→ᵇℝ) (x : E) :
    quadraticDilationPotential E a V x=a^2*V (a • x) := rfl

#print axioms dilationL2Equiv
#print axioms dilationL2Equiv_schwartz
#print axioms laplacian_dilationSchwartz

end Cantor.EuclideanTensor
