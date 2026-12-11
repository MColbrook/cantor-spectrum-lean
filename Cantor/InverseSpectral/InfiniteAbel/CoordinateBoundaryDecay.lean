module

public import Cantor.InverseSpectral.InfiniteAbel.BoundedCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.LocalBoundaryDecay

/-! # Actual boundary decay for finite harmonic coordinates

The coordinate is nonnegative and zero on the left spectral carrier;
its complement is nonnegative and zero on the right carrier. The local
sub-mean definition proves subharmonicity through the relevant carrier.
The original homogeneous set then gives a genuine geometric boundary
modulus, with radius depending only on the chosen physical gap and point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem subharmonicOn_normalizedHarmonicCoordinate_left (k : Fin N) :
    SubharmonicOn (D.normalizedHarmonicCoordinate k) {z : ℂ|z.re<D.right k} := by
  refine ⟨(D.continuous_normalizedHarmonicCoordinate k).continuousOn,fun z hz=>?_⟩
  by_cases hzK : z∈realCarrier D.finiteBands
  · apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro r
    rw [D.normalizedHarmonicCoordinate_spectral_value k hzK,ite_eq_right (not_le.mpr hz)]
    exact average_nonneg (D.normalizedHarmonicCoordinate_nonneg k)
  · exact (D.harmonicOnNhd_normalizedHarmonicCoordinate k).subharmonicOn.frequently_le_setAverage z hzK

theorem subharmonicOn_normalizedHarmonicCoordinate_complement_right (k : Fin N) :
    SubharmonicOn (fun z : ℂ=>1-D.normalizedHarmonicCoordinate k z)
      {z : ℂ|D.left k<z.re} := by
  have hnonneg : ∀z : ℂ,0≤1-D.normalizedHarmonicCoordinate k z :=
    fun z=>sub_nonneg.mpr (D.normalizedHarmonicCoordinate_le_one k z)
  refine ⟨(continuous_const.sub (D.continuous_normalizedHarmonicCoordinate k)).continuousOn,fun z hz=>?_⟩
  by_cases hzK : z∈realCarrier D.finiteBands
  · have hright : D.right k≤z.re := by
      by_contra hbad
      exact hzK.2.2 (mem_iUnion.mpr ⟨k,⟨hz,lt_of_not_ge hbad⟩⟩)
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro r
    rw [D.normalizedHarmonicCoordinate_spectral_value k hzK,ite_eq_left hright,sub_self]
    exact average_nonneg hnonneg
  · have hH := (harmonicOnNhd_const (1:ℝ)).sub (D.harmonicOnNhd_normalizedHarmonicCoordinate k)
    exact hH.subharmonicOn.frequently_le_setAverage z hzK

theorem normalizedCoordinate_left_boundary_decay {E : Set ℝ} (hE : IsClosed E)
    (hsub : E⊆D.finiteBands) (k : Fin N) {c kappa : ℝ} (hc : c<D.right k)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) :
    ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤((D.right k-c)/2)/(8:ℝ)^n →
      D.normalizedHarmonicCoordinate k z≤(1-Real.log 2/densityBarrierDenominator kappa)^n := by
  let R : ℝ := (D.right k-c)/2
  have hR : 0<R := by dsimp [R];linarith
  have hre {z : ℂ} : z.re-c≤‖z-(c:ℂ)‖ := by
    have h : |z.re-c|≤‖z-(c:ℂ)‖ := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm (z-(c:ℂ)))
    exact (le_abs_self _).trans h
  have hlocal : SubharmonicOn (D.normalizedHarmonicCoordinate k) (ball (c:ℂ) R) :=
    (D.subharmonicOn_normalizedHarmonicCoordinate_left k).mono (by
      intro z hz
      have hdist : ‖z-(c:ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hz
      change z.re<D.right k
      dsimp [R] at hdist
      linarith [hre (z:=z)])
  have hzero : ∀ξ∈realCarrier E,‖ξ-(c:ℂ)‖≤R → D.normalizedHarmonicCoordinate k ξ=0 := by
    intro ξ hξ hdist
    have hlt : ξ.re<D.right k := by dsimp [R] at hdist;linarith [hre (z:=ξ)]
    rw [D.normalizedHarmonicCoordinate_spectral_value k ⟨hξ.1,hsub hξ.2⟩,
      ite_eq_right (not_le.mpr hlt)]
  simpa only [one_mul] using local_homogeneous_boundary_geometric_decay hE hR hk hk1 hden
    hlocal (D.continuous_normalizedHarmonicCoordinate k) hzero zero_le_one
    (fun z _=>D.normalizedHarmonicCoordinate_le_one k z)

theorem normalizedCoordinate_right_boundary_decay {E : Set ℝ} (hE : IsClosed E)
    (hsub : E⊆D.finiteBands) (k : Fin N) {c kappa : ℝ} (hc : D.left k<c)
    (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) :
    ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤((c-D.left k)/2)/(8:ℝ)^n →
      1-D.normalizedHarmonicCoordinate k z≤(1-Real.log 2/densityBarrierDenominator kappa)^n := by
  let R : ℝ := (c-D.left k)/2
  have hR : 0<R := by dsimp [R];linarith
  have hre {z : ℂ} : c-z.re≤‖z-(c:ℂ)‖ := by
    exact (le_abs_self _).trans (by
      simpa only [Complex.sub_re,Complex.ofReal_re,norm_sub_rev (c:ℂ) z] using
        Complex.abs_re_le_norm ((c:ℂ)-z))
  have hlocal : SubharmonicOn (fun z : ℂ=>1-D.normalizedHarmonicCoordinate k z) (ball (c:ℂ) R) :=
    (D.subharmonicOn_normalizedHarmonicCoordinate_complement_right k).mono (by
      intro z hz
      have hdist : ‖z-(c:ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hz
      change D.left k<z.re
      dsimp [R] at hdist
      linarith [hre (z:=z)])
  have hzero : ∀ξ∈realCarrier E,‖ξ-(c:ℂ)‖≤R → 1-D.normalizedHarmonicCoordinate k ξ=0 := by
    intro ξ hξ hdist
    have hlt : D.left k<ξ.re := by dsimp [R] at hdist;linarith [hre (z:=ξ)]
    have hright : D.right k≤ξ.re := by
      by_contra hbad
      exact (hsub hξ.2).2 (mem_iUnion.mpr ⟨k,⟨hlt,lt_of_not_ge hbad⟩⟩)
    rw [D.normalizedHarmonicCoordinate_spectral_value k ⟨hξ.1,hsub hξ.2⟩,
      ite_eq_left hright,sub_self]
  simpa only [one_mul] using local_homogeneous_boundary_geometric_decay hE hR hk hk1 hden
    hlocal (continuous_const.sub (D.continuous_normalizedHarmonicCoordinate k)) hzero zero_le_one
    (fun z _=>by linarith [D.normalizedHarmonicCoordinate_nonneg k z])

#print axioms subharmonicOn_normalizedHarmonicCoordinate_left
#print axioms subharmonicOn_normalizedHarmonicCoordinate_complement_right
#print axioms normalizedCoordinate_left_boundary_decay
#print axioms normalizedCoordinate_right_boundary_decay

end Cantor.InverseSpectral.Realization.FiniteGapData
