module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindSteps
public import Cantor.InverseSpectral.InfiniteAbel.FirstKindGlobalLimit
public import Cantor.InverseSpectral.Realization.Boundary.UnboundedComparison

/-! # The actual normalized finite harmonic coordinates

The inverse of the genuine period matrix is expanded in the ordinary
coordinate basis. Its finite linear combination of the proved first-kind
harmonic functions constructs the coordinate on the entire finite Denjoy
domain. Its actual carrier values are the spectral step function. The
single infinity limit is identified by the final physical spectral band.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti UpperHalfPlane InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem periodInverse_coordinate_expansion (v : Fin N→ℝ) (k : Fin N) :
    D.periodEquiv.symm v k=∑i : Fin N,v i*(D.periodEquiv.symm (Pi.single i 1)) k := by
  classical
  have hv : v=∑i : Fin N,v i • Pi.single i (1:ℝ) := by
    ext j
    simp [Pi.single_apply,Finset.sum_ite_eq']
  conv_lhs => rw [hv,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def normalizedHarmonicCoefficient (k i : Fin N) : ℝ :=
  -2*D.criticalGapSign k*(D.periodEquiv.symm (Pi.single i 1)) k

def normalizedHarmonicCoordinate (k : Fin N) (z : ℂ) : ℝ :=
  ∑i : Fin N,D.normalizedHarmonicCoefficient k i*
    (D.firstKindHarmonic i.val z-D.firstKindHarmonic i.val 0)

theorem normalizedHarmonicCoordinate_eq (k : Fin N) (z : ℂ) :
    D.normalizedHarmonicCoordinate k z=
      -2*D.criticalGapSign k*((D.periodEquiv.symm (fun i=>(D.firstKindHarmonic i.val z))) k-
        (D.periodEquiv.symm (fun i=>(D.firstKindHarmonic i.val 0))) k) := by
  rw [D.periodInverse_coordinate_expansion,D.periodInverse_coordinate_expansion]
  simp only [normalizedHarmonicCoordinate,normalizedHarmonicCoefficient,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalizedHarmonicCoordinate_ofReal (k : Fin N) (x : ℝ) :
    D.normalizedHarmonicCoordinate k (x:ℂ)=D.firstKindNormalizedBoundary k x := by
  rw [D.normalizedHarmonicCoordinate_eq]
  have hx : (fun i : Fin N=>D.firstKindHarmonic i.val (x:ℂ))=D.firstKindImaginaryVector x := by
    funext i
    exact D.firstKindHarmonic_ofReal i.val x
  have hzero : (fun i : Fin N=>D.firstKindHarmonic i.val (0:ℂ))=D.firstKindImaginaryVector 0 := by
    funext i
    exact D.firstKindHarmonic_ofReal i.val 0
  rw [hx,hzero]
  rfl

theorem continuous_normalizedHarmonicCoordinate (k : Fin N) :
    Continuous (D.normalizedHarmonicCoordinate k) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((D.continuous_firstKindHarmonic i.val).sub continuous_const)

theorem harmonicOnNhd_normalizedHarmonicCoordinate (k : Fin N) :
    HarmonicOnNhd (D.normalizedHarmonicCoordinate k) (realCarrier D.finiteBands)ᶜ := by
  classical
  have hsum : ∀s : Finset (Fin N),HarmonicOnNhd
      (fun z : ℂ=>∑i∈s,D.normalizedHarmonicCoefficient k i*
        (D.firstKindHarmonic i.val z-D.firstKindHarmonic i.val 0))
      (realCarrier D.finiteBands)ᶜ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using harmonicOnNhd_const (0:ℝ)
    | @insert i s hi ih =>
      have ht := ((D.harmonicOnNhd_firstKindHarmonic i.val).sub
        (harmonicOnNhd_const (D.firstKindHarmonic i.val 0))).const_smul
        (c:=D.normalizedHarmonicCoefficient k i)
      convert! ht.add ih using 1 <;> ext z <;>
        simp only [Finset.sum_insert hi,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact hsum Finset.univ

theorem normalizedHarmonicCoordinate_spectral_value (k : Fin N) {z : ℂ}
    (hz : z∈realCarrier D.finiteBands) :
    D.normalizedHarmonicCoordinate k z=if D.right k≤z.re then (1:ℝ) else 0 := by
  have heq : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [heq,D.normalizedHarmonicCoordinate_ofReal]
  simpa only [Complex.ofReal_re] using D.firstKindNormalizedBoundary_spectral_value k hz.2

theorem exists_tendsto_normalizedHarmonicCoordinate_cobounded (k : Fin N) :
    ∃c : ℝ,Tendsto (D.normalizedHarmonicCoordinate k) (cobounded ℂ) (𝓝 c) := by
  choose c hc using D.exists_tendsto_firstKindHarmonic_cobounded
  exact ⟨∑i : Fin N,D.normalizedHarmonicCoefficient k i*(c i-D.firstKindHarmonic i.val 0),
    tendsto_finsetSum _ (fun i _=>(hc i).sub_const _ |>.const_mul _)⟩

theorem tendsto_normalizedHarmonicCoordinate_cobounded (k : Fin N) :
    Tendsto (D.normalizedHarmonicCoordinate k) (cobounded ℂ) (𝓝 1) := by
  obtain ⟨c,hc⟩ := D.exists_tendsto_normalizedHarmonicCoordinate_cobounded k
  have hray : Tendsto (fun x : ℝ=>(x:ℂ)) atTop (cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [id_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  have hfinal : ∀ᶠx : ℝ in atTop,D.normalizedHarmonicCoordinate k (x:ℂ)=1 := by
    filter_upwards [eventually_ge_atTop (max 0 (∑j : Fin N,D.right j))] with x hx
    have hpos : 0≤x := (le_max_left _ _).trans hx
    have hright : ∀j : Fin N,D.right j≤x := by
      intro j
      exact (Finset.single_le_sum (fun l _=>((D.left_pos l).trans (D.width_pos l)).le)
        (Finset.mem_univ j)).trans ((le_max_right _ _).trans hx)
    have hband : x∈D.finiteBands := by
      refine ⟨hpos,?_⟩
      intro hbad
      rcases mem_iUnion.mp hbad with ⟨j,hj⟩
      exact (not_lt.mpr (hright j)) hj.2
    rw [D.normalizedHarmonicCoordinate_ofReal,D.firstKindNormalizedBoundary_spectral_value k hband,
      if_pos (hright k)]
  have heq : (fun x : ℝ=>D.normalizedHarmonicCoordinate k (x:ℂ))=ᶠ[atTop] (fun _=>1) := hfinal
  have hc1 : c=(1:ℝ) := tendsto_nhds_unique (hc.comp hray) (tendsto_const_nhds.congr' heq.symm)
  rwa [hc1] at hc

#print axioms periodInverse_coordinate_expansion
#print axioms normalizedHarmonicCoordinate_eq
#print axioms normalizedHarmonicCoordinate_ofReal
#print axioms continuous_normalizedHarmonicCoordinate
#print axioms harmonicOnNhd_normalizedHarmonicCoordinate
#print axioms normalizedHarmonicCoordinate_spectral_value
#print axioms exists_tendsto_normalizedHarmonicCoordinate_cobounded
#print axioms tendsto_normalizedHarmonicCoordinate_cobounded

end Cantor.InverseSpectral.Realization.FiniteGapData
