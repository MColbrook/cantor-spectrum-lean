module

public import Cantor.Operators.LocalizedHerglotz
public import Cantor.InverseSpectral.Realization.CayleyNevanlinna
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Herglotz
import all TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# Actual diagonal spectral AC from circle AC away from the Cayley pole

The boundary Cayley pushforward already deletes the point 1. Therefore local
Hardy control away from that point suffices for absolute continuity of the
actual real Nevanlinna measure; no additional atom-at-infinity hypothesis is
needed. Canonical uniqueness identifies that measure with the actual PVM
diagonal of a self-adjoint operator. The Nevanlinna transport proof adapts
the independent inverse-spectral agent's CayleyNevanlinna source.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization
open scoped Real Topology ENNReal InnerProductSpace

theorem cayleyPushforward_ac_of_off_one_ac {mu : Measure Circle}
    (hmu : mu.restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure) :
    mu.cayleyPushforward ≪ (volume:Measure ℝ) := by
  rw [Measure.cayleyPushforward]
  exact (hmu.map (by fun_prop)).trans normalizedCircle_inverseCayley_absolutelyContinuous

theorem exists_ac_nevanlinna_of_circle_off_one
    {F G : ℂ → ℂ} {mu : Measure Circle} [IsFiniteMeasure mu]
    (hAC : mu.restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure)
    (hrep : ∀ w ∈ ball (0:ℂ) 1, F w=mu.herglotzTransform w+(F 0).im*I)
    (hvalue : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F ((z-I)/(z+I))=-I*G z) :
    ∃ (a b : ℝ) (nu : Measure ℝ), 0 ≤ b ∧ IsPoissonFinite nu ∧ nu ≪ volume ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        G z=(a:ℂ)+(b:ℂ)*z+∫ t, subtractedResolventKernel z t ∂nu := by
  let nu := mu.cayleyPushforward.withDensity (fun x : ℝ => ENNReal.ofReal (1+x^2))
  have hPF : IsPoissonFinite nu := by
    rw [isPoissonFinite_iff_lintegral_lt_top,Measure.lintegral_inv_one_add_sq_withDensity]
    exact measure_lt_top _ _
  have hnuAC : nu ≪ (volume:Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).trans (cayleyPushforward_ac_of_off_one_ac hAC)
  refine ⟨-(F 0).im,mu.real {1},nu,measureReal_nonneg,hPF,hnuAC,?_⟩
  intro z hz
  have hw := bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
  have hrot : G z=I*mu.herglotzTransform ((z-I)/(z+I))-(F 0).im := by
    calc
      _ = I*F ((z-I)/(z+I)) := by
        rw [hvalue z hz]
        simp [← mul_assoc]
      _ = _ := by
        rw [hrep _ hw,mul_add]
        have hc : I*((((F 0).im:ℝ):ℂ)*I)=-(((F 0).im:ℝ):ℂ) := by
          rw [mul_left_comm I _ I,I_mul_I]
          simp
        rw [hc]
        ring
  rw [hrot,I_mul_herglotzTransform_cayley_eq mu hz]
  change (mu.real {1}:ℂ)*z+(∫ x, nevanlinnaKernel z x ∂mu.cayleyPushforward)-(F 0).im =
    (-(F 0).im:ℝ)+(mu.real {1}:ℂ)*z+∫ t, subtractedResolventKernel z t ∂nu
  rw [show (∫ t, subtractedResolventKernel z t ∂nu)=
      ∫ x, nevanlinnaKernel z x ∂mu.cayleyPushforward from
        Measure.integral_subtractedResolventKernel_withDensity _ (ne_of_gt hz)]
  push_cast
  ring

/-- AC of the genuine scalar spectral measure, rather than a merely
auxiliary representing measure. -/
theorem spectralPVM_diag_ac_of_circle_off_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    {F : ℂ → ℂ} {mu : Measure Circle} [IsFiniteMeasure mu]
    (hAC : mu.restrict ({1}:Set Circle)ᶜ ≪ normalizedCircleMeasure)
    (hrep : ∀ w ∈ ball (0:ℂ) 1, F w=mu.herglotzTransform w+(F 0).im*I)
    (hvalue : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F ((z-I)/(z+I))=I*⟪v,A.resolvent z v⟫_ℂ) :
    (A.spectralPVM hA).diag v ≪ (volume:Measure ℝ) := by
  have hvalue' : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F ((z-I)/(z+I))=-I*(-⟪v,A.resolvent z v⟫_ℂ) := by
    intro z hz
    rw [hvalue z hz]
    ring
  obtain ⟨a,b,nu,_,hPF,hnuAC,hnuRep⟩ :=
    exists_ac_nevanlinna_of_circle_off_one hAC hrep hvalue'
  have hEq := hA.eq_spectralPVM_diag_of_eq_subtractedResolventKernel_add v
    ((isPoissonFinite_iff_lintegral_lt_top nu).mp hPF) hnuRep
  rw [← hEq]
  exact hnuAC

end Cantor.Operators

#print axioms Cantor.Operators.cayleyPushforward_ac_of_off_one_ac
#print axioms Cantor.Operators.exists_ac_nevanlinna_of_circle_off_one
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_circle_off_one
