module

public import Cantor.ThinSpectrum.Minimum
public import Cantor.AlmostPeriodic.Operations
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-! # Exact constant shifts and genuine spectral-minimum normalization

Subtracting a constant from the actual potential is proved to be the
ordinary scalar shift of the same H2-domain operator. The canonical
resolvent shift theorem gives exact spectral translation. Subtracting
the actual attained minimum therefore produces spectral minimum zero,
preserves limit periodicity, and costs at most twice the potential norm.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators TauCeti MeasureTheory Set
open scoped BoundedContinuousFunction

theorem potentialOp_const_apply (c : ℝ) (f : L2Space ℝ) :
    potentialOp (BoundedContinuousFunction.const ℝ c) f=(c:ℂ) • f := by
  apply Lp.ext
  filter_upwards [potentialOp_ae (BoundedContinuousFunction.const ℝ c) f,
    Lp.coeFn_smul (c:ℂ) f] with x hp hs
  rw [hp,hs]
  rfl

theorem schrodinger_sub_const_eq_subScalar (V : ℝ →ᵇ ℝ) (c : ℝ) :
    schrodinger (V-BoundedContinuousFunction.const ℝ c)=(schrodinger V).subScalar (c:ℂ) := by
  apply LinearPMap.ext (f := schrodinger (V-BoundedContinuousFunction.const ℝ c))
    (g := (schrodinger V).subScalar (c:ℂ)) (by rw [LinearPMap.subScalar_domain]; rfl)
  intro f hf hg
  have hg' : f∈h2Domain ℝ := by simpa only [LinearPMap.subScalar_domain,schrodinger_domain] using hg
  rw [LinearPMap.subScalar_apply]
  change negativeLaplacian ℝ ⟨f,hf⟩+potentialOp (V-BoundedContinuousFunction.const ℝ c) f=
    (negativeLaplacian ℝ ⟨f,hg'⟩+potentialOp V f)-(c:ℂ) • f
  rw [potentialOp_sub,sub_apply,potentialOp_const_apply]
  abel

theorem mem_schrodingerSpectrum_sub_const_iff (V : ℝ →ᵇ ℝ) (c E : ℝ) :
    E∈schrodingerSpectrum (V-BoundedContinuousFunction.const ℝ c) ↔ E+c∈schrodingerSpectrum V := by
  change (E:ℂ)∈complexSpectrum (schrodinger (V-BoundedContinuousFunction.const ℝ c)) ↔
    ((E+c:ℝ):ℂ)∈complexSpectrum (schrodinger V)
  rw [complexSpectrum_eq_canonical,complexSpectrum_eq_canonical,
    schrodinger_sub_const_eq_subScalar,LinearPMap.mem_spectrum_iff,LinearPMap.mem_spectrum_iff]
  simpa only [Complex.ofReal_add] using not_congr
    (LinearPMap.mem_resolventSet_subScalar_iff (A := schrodinger V) (omega := (c:ℂ)) (lambda := (E:ℂ)))

def normalizedPotential (V : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  V-BoundedContinuousFunction.const ℝ (spectralMinimum V)

theorem normalizedPotential_spectral_min_zero (V : ℝ →ᵇ ℝ) :
    IsLeast (schrodingerSpectrum (normalizedPotential V)) 0 := by
  have hleast := spectralMinimum_isLeast V
  constructor
  · rw [normalizedPotential,mem_schrodingerSpectrum_sub_const_iff,zero_add]
    exact hleast.1
  · intro E hE
    rw [normalizedPotential,mem_schrodingerSpectrum_sub_const_iff] at hE
    have h := hleast.2 hE
    linarith

theorem normalizedPotential_norm_le (V : ℝ →ᵇ ℝ) : ‖normalizedPotential V‖ ≤ 2*‖V‖ := by
  have hnorm := norm_sub_le V (BoundedContinuousFunction.const ℝ (spectralMinimum V))
  rw [BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs] at hnorm
  exact hnorm.trans (by linarith [abs_spectralMinimum_le_norm V])

theorem normalizedPotential_limitPeriodic {V : ℝ →ᵇ ℝ} (hV : Cantor.LimitPeriodic V) :
    Cantor.LimitPeriodic (normalizedPotential V) := hV.sub_const (spectralMinimum V)

#print axioms schrodinger_sub_const_eq_subScalar
#print axioms mem_schrodingerSpectrum_sub_const_iff
#print axioms normalizedPotential_spectral_min_zero
#print axioms normalizedPotential_norm_le
#print axioms normalizedPotential_limitPeriodic

end Cantor.ThinSpectrum
