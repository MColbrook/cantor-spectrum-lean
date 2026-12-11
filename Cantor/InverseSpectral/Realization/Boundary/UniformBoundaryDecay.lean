module

public import Cantor.InverseSpectral.Realization.Boundary.FiniteMartinBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual common boundary decay of finite spectral Martin functions

The original homogeneous set is contained in each finite filled-gap
spectrum. Global subharmonicity and the proved physical-budget bound
therefore give a common modulus at each original spectral point, uniform
in the finite gap count. The comparison's common bound and zero-boundary
premises are discharged by the actual finite construction.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane TauCeti InnerProductSpace MeasureTheory
open scoped Topology BigOperators

theorem finiteMartin_original_boundary_geometric_decay {E : Set ℝ} (hE : IsClosed E)
    {N : ℕ} (D : FiniteGapData N) {G c kappa : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G)
    (hsub : E⊆D.finiteBands) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) :
    ∀n : ℕ, ∀z : ℂ, ‖z-(c:ℂ)‖≤1/(8:ℝ)^n →
      D.finiteMartin z≤(Real.sqrt (|c|+1)+1+G/2)*
        (1-Real.log 2/densityBarrierDenominator kappa)^n := by
  have hG0 : 0≤G := (Finset.sum_nonneg (fun j _ => (sub_pos.mpr (D.width_pos j)).le)).trans hG
  exact homogeneous_boundary_geometric_decay hE (by norm_num : (0:ℝ)<1) hk hk1 hden
    (D.subharmonicOn_univ_finiteMartin.mono (subset_univ _)) D.continuous_finiteMartin
    (fun ξ hξ => D.finiteMartin_zero_on_spectrum ⟨hξ.1,hsub hξ.2⟩)
    (by positivity) (fun z hz => D.finiteMartin_le_uniform_ball hG hz)

theorem exists_uniform_finiteMartin_boundary_modulus {E : Set ℝ} (hE : IsClosed E)
    {k : ℕ→ℕ} (D : ∀n, FiniteGapData (k n)) {G c kappa : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G)
    (hsub : ∀n, E⊆(D n).finiteBands) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ∃delta : ℝ, 0<delta ∧ ∀n : ℕ, ∀z : ℂ, ‖z-(c:ℂ)‖≤delta →
      (D n).finiteMartin z<epsilon := by
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator kappa
  have hq : q∈Ioo (0:ℝ) 1 := densityBarrier_contraction_mem_Ioo hk hk1
  have hpow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have hlim : Tendsto (fun n : ℕ => (Real.sqrt (|c|+1)+1+G/2)*q^n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (Real.sqrt (|c|+1)+1+G/2)
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hlim).2 epsilon hepsilon).exists
  refine ⟨1/(8:ℝ)^m,by positivity,fun n z hz => ?_⟩
  exact (finiteMartin_original_boundary_geometric_decay hE (D n) (hG n) (hsub n)
    hk hk1 hden m z hz).trans_lt hm

#print axioms finiteMartin_original_boundary_geometric_decay
#print axioms exists_uniform_finiteMartin_boundary_modulus

end Cantor.InverseSpectral.Realization.Boundary
