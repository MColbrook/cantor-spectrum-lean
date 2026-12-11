module

public import Cantor.ThinSpectrum.SharpBandCount.Multiplicity
public import Cantor.ThinSpectrum.SharpBandCount.ParabolicVariation
public import Cantor.ThinSpectrum.BandCount.Edges

/-! # The genuine spectral multiplicity budget at all periodic band edges

Stationary edges consume two dimensions of the actual double-period spectral
window. All other edges consume at least one. The total weighted budget is
bounded by the proved low Fourier-mode dimension, with its exact integer
cutoff retained for the final sharp band count.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.ThinSpectrum.SharpBandCount

open IDS TauCeti CircleSobolev Cantor.Operators BandCount MeasureTheory Set
open scoped BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eigenKernel_le_window (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A)
    (R energy : ℝ) (hbound : |energy|≤R) :
    eigenKernel A (energy:ℂ)≤(window A hA R).range := by
  intro x hx
  obtain ⟨hd,hEq⟩ := LinearPMap.mem_ker_subScalar_iff.mp hx
  have hproj := LinearPMap.spectralPVM_proj_apply_of_apply_eq_smul hA
    (B:={s : ℝ | ‖(s:ℂ)‖≤R})
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const) ⟨x,hd⟩ hEq
  have hm : energy∈{s : ℝ | ‖(s:ℂ)‖≤R} := by
    simpa only [Set.mem_setOf_eq,Complex.norm_real,Real.norm_eq_abs] using hbound
  rw [Set.indicator_of_mem hm,Pi.one_apply,one_smul] at hproj
  exact ⟨x,hproj⟩

variable {T : ℝ} [Fact (0<T)]

local instance doublePeriodPositive : Fact (0<2*T) := ⟨by have hT : 0<T := Fact.out;linarith⟩

def doublePotential (V : ℝ→ᵇℝ) (hper : Function.Periodic (V:ℝ→ℝ) T) : C(AddCircle (2*T),ℝ) :=
  circlePotential V (by simpa only [two_nsmul,two_mul] using hper.nsmul 2)

def doublePeriodicOperator (V : ℝ→ᵇℝ) (hper : Function.Periodic (V:ℝ→ℝ) T) :=
  periodicSchrodinger (2*T) (doublePotential V hper)

@[simp] theorem doublePotential_coe (V : ℝ→ᵇℝ) (hper : Function.Periodic (V:ℝ→ℝ) T) (x : ℝ) :
    doublePotential V hper (x:AddCircle (2*T))=V x := rfl

def edgeCapacity (V : ℝ→ℝ) (T energy : ℝ) : ℕ :=
  if deriv (discriminant V T) energy=0 then 2 else 1

theorem edgeCapacity_le_finrank (V : ℝ→ᵇℝ) (hper : Function.Periodic (V:ℝ→ℝ) T)
    (energy : ℝ) (hedge : |discriminant V T energy|=2) :
    edgeCapacity V T energy≤Module.finrank ℂ (eigenKernel (doublePeriodicOperator V hper) (energy:ℂ)) := by
  let A := doublePeriodicOperator V hper
  let hA := periodicSchrodinger_isSelfAdjoint (doublePotential V hper)
  have hcompact := periodicSchrodinger_hasCompactResolvent (doublePotential V hper)
  by_cases hstat : deriv (discriminant V T) energy=0
  · simp only [edgeCapacity,hstat,ite_true]
    have hfun : (fun x : ℝ=>doublePotential V hper (x:AddCircle (2*T)))=V := by funext x;rfl
    have hmon : realFundamental (fun x : ℝ=>doublePotential V hper (x:AddCircle (2*T))) energy (2*T)=1 := by
      rw [hfun]
      exact double_period_identity_of_stationary_edge V.continuous hper Fact.out hedge hstat
    obtain ⟨W,hWnorm,hWnon⟩ := exists_small_nonscalar_multiplication_at_identity
      (doublePotential V hper) energy hmon (epsilon:=1) (by norm_num)
    letI : FiniteDimensional ℂ (eigenKernel A (energy:ℂ)) :=
      eigenKernel_finiteDimensional A hcompact (energy:ℂ)
    exact finrank_ge_two_of_nonscalar (eigenCompression A hA (energy:ℂ) (periodicPotentialOp W))
      (eigenCompression_symmetric A hA (energy:ℂ) (periodicPotentialOp W) (periodicPotentialOp_symmetric W)) hWnon
  · simp only [edgeCapacity,hstat,ite_false]
    have hspec : energy∈A.realSpectrum := by
      simpa only [A,doublePeriodicOperator,doublePotential] using
        edge_mem_double_period_spectrum (Fact.out:0<T) V hper energy hedge
    have hpos := finrank_eigenKernel_pos_of_mem_spectrum A hcompact (energy:ℂ)
      (LinearPMap.mem_realSpectrum_iff.mp hspec)
    change 1≤Module.finrank ℂ (eigenKernel A (energy:ℂ))
    exact hpos

theorem sum_edgeCapacity_le_cutoff (V : ℝ→ᵇℝ) (hper : Function.Periodic (V:ℝ→ℝ) T)
    {R : ℝ} (hR : 0≤R) (F : Finset ℝ)
    (hbound : ∀ e∈F,|e|≤R) (hedge : ∀ e∈F,|discriminant V T e|=2) :
    (∑ e : F,edgeCapacity V T e.val)≤2*cutoffIndex (2*T) (R+‖doublePotential V hper‖)+1 := by
  let A := doublePeriodicOperator V hper
  let hA := periodicSchrodinger_isSelfAdjoint (doublePotential V hper)
  let U := (window A hA R).range
  let N := cutoffIndex (2*T) (R+‖doublePotential V hper‖)
  have hgap := cutoffIndex_gap (Fact.out:0<2*T) (add_nonneg hR (norm_nonneg (doublePotential V hper)))
  have hfreq := fun n hn=>frequency_inside_cutoff (2*T) (Fact.out:0<2*T) N (n:=n) hn
  letI : FiniteDimensional ℂ U := periodicWindow_finiteDimensional (doublePotential V hper) hR N hgap hfreq
  have hKU (e : F) : eigenKernel A (e.val:ℂ)≤U := eigenKernel_le_window A hA R e.val (hbound e.val e.property)
  have hsum := sum_eigenKernel_finrank_le A hA
    (periodicSchrodinger_hasCompactResolvent (doublePotential V hper))
    (fun e : F=>e.val) Subtype.val_injective U hKU
  have hdim := periodicWindow_finrank_le (doublePotential V hper) hR N hgap hfreq
  have hcap : (∑ e : F,edgeCapacity V T e.val)≤∑ e : F,Module.finrank ℂ (eigenKernel A (e.val:ℂ)) :=
    Finset.sum_le_sum (fun e he=>edgeCapacity_le_finrank V hper e.val (hedge e.val e.property))
  exact hcap.trans (hsum.trans hdim)

theorem count_le_cutoff_add_one {N K C : ℕ} (hincident : 2*N≤C+2) (hbudget : C≤2*K+1) :
    N≤K+1 := by omega

#print axioms edgeCapacity_le_finrank
#print axioms sum_edgeCapacity_le_cutoff

end Cantor.ThinSpectrum.SharpBandCount
