module

public import Cantor.ThinSpectrum.DoubleEdgeReduction
public import Mathlib.Data.Finset.Prod

/-!
# A finite genuine resolvent cover with one common superperiod

This is the compactness and integer-period bookkeeping step. Its explicit
input is pointwise existence of actual uniformly small periodic perturbations
removing the energy from the genuine spectrum. Compactness chooses finitely
many, and the product of their integer superperiod multipliers is a common
period. The input is not an axiom and is not asserted here to be constructed.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem finite_common_period_resolvent_cover (V : ℝ →ᵇ ℝ) {T epsilon R : ℝ}
    (hT : 0 < T) (hR : 0 ≤ R)
    (hpoint : ∀ E∈Icc (-R) R, ∃ N : ℕ, 0 < N ∧ ∃ W : ℝ →ᵇ ℝ,
      Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖W-V‖ < epsilon ∧ E∉schrodingerSpectrum W) :
    ∃ N : ℕ, 0 < N ∧ ∃ ell : ℕ, 0 < ell ∧ ∃ W : Fin ell → ℝ →ᵇ ℝ,
      (∀ j, Function.Periodic (W j : ℝ → ℝ) ((N:ℝ)*T)) ∧
      (∀ j, ‖W j-V‖ < epsilon) ∧
      ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j) := by
  classical
  let K := Icc (-R) R
  have hwitness (i : K) := hpoint i i.property
  choose N hN W hWp hWclose hWnot using hwitness
  have hpointTrace (E : ℝ) (hE : E∈K) :
      ∃ i : K, 2 < |(realFundamental (W i) E ((N i:ℝ)*T)) 0 0+
        (realFundamental (W i) E ((N i:ℝ)*T)) 1 1| := by
    let i : K := ⟨E,hE⟩
    refine ⟨i,lt_of_not_ge (fun hh => hWnot i ?_)⟩
    exact (mem_schrodingerSpectrum_iff_abs_trace_le_two (W i)
      (mul_pos (by exact_mod_cast hN i) hT) (hWp i)).mpr hh
  have hKne : K.Nonempty := ⟨0,by constructor <;> linarith⟩
  obtain ⟨F,eta,heta,hcover⟩ := exists_finite_uniform_trace_cover isCompact_Icc hKne
    (fun i E => realFundamental (W i) E ((N i:ℝ)*T))
    (fun i => continuous_realFundamental_trace (W i).continuous ((N i:ℝ)*T)) hpointTrace
  obtain ⟨i0,hi0,_⟩ := hcover 0 (show (0:ℝ)∈K from ⟨by linarith,by linarith⟩)
  let Ncommon := F.prod N
  have hNcommon : 0 < Ncommon := Finset.prod_pos (fun i _ => hN i)
  have hpcommon (i : K) (hi : i∈F) :
      Function.Periodic (W i : ℝ → ℝ) ((Ncommon:ℝ)*T) := by
    have hdvd : N i∣Ncommon := Finset.dvd_prod_of_mem N hi
    obtain ⟨k,hk⟩ := hdvd
    have harg : ((Ncommon:ℝ)*T)=(k:ℝ)*((N i:ℝ)*T) := by rw [hk]; push_cast; ring
    rw [harg]
    exact (hWp i).nat_mul k
  let ell := Fintype.card ↥F
  let e : ↥F ≃ Fin ell := Fintype.equivFin ↥F
  let family : Fin ell → ℝ →ᵇ ℝ := fun j => W (e.symm j).val
  have hell : 0 < ell := Fintype.card_pos_iff.mpr ⟨⟨i0,hi0⟩⟩
  refine ⟨Ncommon,hNcommon,ell,hell,family,?_,?_,?_⟩
  · intro j
    exact hpcommon _ (e.symm j).property
  · intro j
    exact hWclose _
  · intro E hE
    obtain ⟨i,hi,htr⟩ := hcover E hE
    have hnot : E∉schrodingerSpectrum (W i) :=
      hyperbolic_energy_not_mem_spectrum (W i) (mul_pos (by exact_mod_cast hN i) hT)
        (hWp i) (heta.trans_le htr)
    refine ⟨e ⟨i,hi⟩,?_⟩
    simpa only [family,Equiv.symm_apply_apply] using hnot

#print axioms finite_common_period_resolvent_cover

end Cantor.ThinSpectrum
