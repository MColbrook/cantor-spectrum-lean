module

public import Cantor.InverseSpectral.InfiniteAbel.NormalizedHarmonic

/-! # Genuine Dirichlet bounds for the constructed finite harmonic coordinates

The ordinary maximum principle, actual carrier step values and actual
planar infinity limit prove `0 ≤ omega ≤ 1`. The comparison with a
nonpositive limit is reduced to the previously checked zero-tail theorem
by taking the genuine positive part of a subharmonic function.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem subharmonic_nonpos_of_nonpos_cobounded {K : Set ℂ} (hK : IsClosed K)
    {u : ℂ→ℝ} (hu : SubharmonicOn u Kᶜ) (hc : Continuous u)
    (hboundary : ∀z∈K,u z≤0) {c : ℝ} (hc0 : c≤0)
    (htail : Tendsto u (cobounded ℂ) (𝓝 c)) : ∀z : ℂ,u z≤0 := by
  have hsup : SubharmonicOn (fun z=>max (u z) 0) Kᶜ := by
    convert! hu.sup ((harmonicOnNhd_const (0:ℝ)).subharmonicOn) hK.isOpen_compl using 1
  have hlim : Tendsto (fun z=>max (u z) 0) (cobounded ℂ) (𝓝 0) := by
    simpa only [max_eq_right hc0] using htail.max (tendsto_const_nhds (x:=(0:ℝ)))
  have hle := subharmonic_nonpos_of_zero_cobounded hK hsup (hc.max continuous_const)
    (fun z hz=>max_le (hboundary z hz) le_rfl) hlim
  intro z
  exact (le_max_left (u z) 0).trans (hle z)

#print axioms subharmonic_nonpos_of_nonpos_cobounded

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BoundedContinuousFunction

variable {N : ℕ} (D : FiniteGapData N)

theorem normalizedHarmonicCoordinate_nonneg (k : Fin N) (z : ℂ) :
    0≤D.normalizedHarmonicCoordinate k z := by
  have hlim : Tendsto (fun w : ℂ=> -D.normalizedHarmonicCoordinate k w)
      (cobounded ℂ) (𝓝 (-1)) := (D.tendsto_normalizedHarmonicCoordinate_cobounded k).neg
  have h := InfiniteAbel.subharmonic_nonpos_of_nonpos_cobounded
    (isClosed_realCarrier D.isClosed_finiteBands)
    (D.harmonicOnNhd_normalizedHarmonicCoordinate k).neg.subharmonicOn
    (D.continuous_normalizedHarmonicCoordinate k).neg
    (fun w hw=>by
      change -D.normalizedHarmonicCoordinate k w≤0
      rw [D.normalizedHarmonicCoordinate_spectral_value k hw]
      split_ifs <;> norm_num)
    (by norm_num : (-1:ℝ)≤0) hlim z
  change -D.normalizedHarmonicCoordinate k z≤0 at h
  linarith

theorem normalizedHarmonicCoordinate_le_one (k : Fin N) (z : ℂ) :
    D.normalizedHarmonicCoordinate k z≤1 := by
  have hlim : Tendsto (fun w : ℂ=>D.normalizedHarmonicCoordinate k w-1)
      (cobounded ℂ) (𝓝 0) := by
    simpa only [sub_self] using (D.tendsto_normalizedHarmonicCoordinate_cobounded k).sub_const 1
  have h := subharmonic_nonpos_of_zero_cobounded
    (isClosed_realCarrier D.isClosed_finiteBands)
    ((D.harmonicOnNhd_normalizedHarmonicCoordinate k).sub (harmonicOnNhd_const (1:ℝ))).subharmonicOn
    ((D.continuous_normalizedHarmonicCoordinate k).sub continuous_const)
    (fun w hw=>by
      change D.normalizedHarmonicCoordinate k w-1≤0
      rw [D.normalizedHarmonicCoordinate_spectral_value k hw]
      split_ifs <;> norm_num)
    hlim z
  change D.normalizedHarmonicCoordinate k z-1≤0 at h
  linarith

theorem normalizedHarmonicCoordinate_mem_Icc (k : Fin N) (z : ℂ) :
    D.normalizedHarmonicCoordinate k z∈Icc (0:ℝ) 1 :=
  ⟨D.normalizedHarmonicCoordinate_nonneg k z,D.normalizedHarmonicCoordinate_le_one k z⟩

theorem abs_normalizedHarmonicCoordinate_le_one (k : Fin N) (z : ℂ) :
    |D.normalizedHarmonicCoordinate k z|≤1 := by
  rw [abs_of_nonneg (D.normalizedHarmonicCoordinate_nonneg k z)]
  exact D.normalizedHarmonicCoordinate_le_one k z

def normalizedHarmonicBCF (k : Fin N) : ℂ→ᵇℝ where
  toFun := D.normalizedHarmonicCoordinate k
  continuous_toFun := D.continuous_normalizedHarmonicCoordinate k
  map_bounded' := by
    refine ⟨2,fun z w=>?_⟩
    calc
      dist (D.normalizedHarmonicCoordinate k z) (D.normalizedHarmonicCoordinate k w)
          ≤ |D.normalizedHarmonicCoordinate k z|+|D.normalizedHarmonicCoordinate k w| := by
        simpa only [Real.dist_eq,sub_zero,zero_sub,abs_neg] using
          dist_triangle (D.normalizedHarmonicCoordinate k z) 0 (D.normalizedHarmonicCoordinate k w)
      _ ≤ 2 := by linarith [D.abs_normalizedHarmonicCoordinate_le_one k z,
        D.abs_normalizedHarmonicCoordinate_le_one k w]

theorem norm_normalizedHarmonicBCF_le_one (k : Fin N) : ‖D.normalizedHarmonicBCF k‖≤1 := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  exact D.abs_normalizedHarmonicCoordinate_le_one k

#print axioms normalizedHarmonicCoordinate_nonneg
#print axioms normalizedHarmonicCoordinate_le_one
#print axioms normalizedHarmonicCoordinate_mem_Icc
#print axioms abs_normalizedHarmonicCoordinate_le_one
#print axioms norm_normalizedHarmonicBCF_le_one

end Cantor.InverseSpectral.Realization.FiniteGapData
