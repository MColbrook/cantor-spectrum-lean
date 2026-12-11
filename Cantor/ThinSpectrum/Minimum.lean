module

public import Cantor.ThinSpectrum.LowerBound
public import Cantor.ThinSpectrum.SpectralPerturbation
public import Cantor.ThinSpectrum.FloquetSpectrumInclusion
public import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-! # The genuine spectral minimum and its exact norm bound

The constant free solution supplies the actual spectral point zero. Actual
spectral stability makes every bounded real-potential spectrum nonempty;
the proved quadratic form bounds it below. Closedness then makes its real
infimum an actual minimum, whose absolute value is at most the potential norm.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators TauCeti Set
open scoped BoundedContinuousFunction

theorem isClosed_schrodingerSpectrum (V : ℝ →ᵇ ℝ) : IsClosed (schrodingerSpectrum V) := by
  have hopen : IsOpen (Cantor.Operators.resolventSet (schrodinger V)) := by
    rw [resolventSet_eq_canonical]
    exact (schrodinger V).isOpen_resolventSet
  change IsClosed (Complex.ofReal ⁻¹' (Cantor.Operators.resolventSet (schrodinger V))ᶜ)
  exact hopen.isClosed_compl.preimage Complex.continuous_ofReal

theorem zero_mem_freeSchrodingerSpectrum :
    (0:ℝ)∈schrodingerSpectrum (0 : ℝ →ᵇ ℝ) := by
  have hw : TauCeti.IsHillSolution (fun x => -(0 : ℝ →ᵇ ℝ) x) (0:ℂ) (fun _ => (1:ℂ)) := by
    rw [TauCeti.isHillSolution_iff]
    exact ⟨contDiff_const,fun x => by simp⟩
  apply unit_floquet_solution_mem_spectrum (0 : ℝ →ᵇ ℝ) (rho := 1) (T := 1)
    hw (by norm_num) (by intro h; have hh := congrFun h 0; norm_num at hh)
    (fun x => by simp)
  norm_num

theorem schrodingerSpectrum_nonempty (V : ℝ →ᵇ ℝ) : (schrodingerSpectrum V).Nonempty := by
  obtain ⟨E,hE,_⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt (0 : ℝ →ᵇ ℝ) V
    zero_mem_freeSchrodingerSpectrum (show ‖(0 : ℝ →ᵇ ℝ)-V‖ < ‖V‖+1 by simp)
  exact ⟨E,hE⟩

def spectralMinimum (V : ℝ →ᵇ ℝ) : ℝ := sInf (schrodingerSpectrum V)

theorem spectralMinimum_isLeast (V : ℝ →ᵇ ℝ) :
    IsLeast (schrodingerSpectrum V) (spectralMinimum V) := by
  have hbounded : BddBelow (schrodingerSpectrum V) :=
    ⟨-‖V‖,fun E hE => schrodingerSpectrum_subset_Ici_neg_norm V hE⟩
  exact ⟨(isClosed_schrodingerSpectrum V).csInf_mem (schrodingerSpectrum_nonempty V) hbounded,
    fun E hE => csInf_le hbounded hE⟩

theorem abs_spectralMinimum_le_norm (V : ℝ →ᵇ ℝ) : |spectralMinimum V| ≤ ‖V‖ := by
  have hleast := spectralMinimum_isLeast V
  apply abs_le.mpr
  refine ⟨schrodingerSpectrum_subset_Ici_neg_norm V hleast.1,?_⟩
  by_contra hn
  have hgt : ‖V‖ < spectralMinimum V := lt_of_not_ge hn
  let r := (spectralMinimum V+‖V‖)/2
  have hr : ‖(0 : ℝ →ᵇ ℝ)-V‖ < r := by
    simp only [zero_sub,norm_neg]
    dsimp only [r]
    linarith
  obtain ⟨E,hE,hnear⟩ := exists_schrodingerSpectrum_near_of_norm_sub_lt (0 : ℝ →ᵇ ℝ) V
    zero_mem_freeSchrodingerSpectrum hr
  simp only [sub_zero] at hnear
  have hm := hleast.2 hE
  dsimp only [r] at hnear
  linarith [le_abs_self E]

#print axioms zero_mem_freeSchrodingerSpectrum
#print axioms schrodingerSpectrum_nonempty
#print axioms spectralMinimum_isLeast
#print axioms abs_spectralMinimum_le_norm

end Cantor.ThinSpectrum
