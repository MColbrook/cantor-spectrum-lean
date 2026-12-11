module

public import Cantor.Operators.FiniteDenjoyMartinLimit
public import Cantor.InverseSpectral.HomogeneousPW.SquarePerronDensity
public import Cantor.InverseSpectral.Realization.Boundary.CriticalHeightLimit
public import TauCeti.Analysis.PDE.Harnack.Planar
import all Mathlib.Basic.Complex.Basic

/-! # Actual fixed-pole Green values are bounded by the Martin heights

The genuine square pullback of a real-gap Green kernel is nonnegative
and harmonic on the upper half-plane. Canonical planar Harnack on the
disk with center `iy` and radius `y` compares its values at `i` and `iy`.
Actual Green reciprocity and the proved negative-pole Martin limit give
`G(-1,x) ≤ 4 M(x)`. In particular the actual finite critical-point Green
sum is at most four times the actual sum of slit heights. The constant
four is a proved bound, not a sharpness claim or a numerical oracle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Complex Filter InnerProductSpace Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

theorem harmonic_upper_ray_harnack {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (hnonneg : ∀z∈upperHalfPlaneSet,0 ≤ u z) {y : ℝ} (hy : 1 ≤ y) :
    u I ≤ 2*y*u ((y:ℂ)*I) := by
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hball : ball ((y:ℂ)*I) y ⊆ upperHalfPlaneSet := by
    intro z hz
    have hnorm : ‖z-(y:ℂ)*I‖ < y := mem_ball_iff_norm.mp hz
    have him := (Complex.abs_im_le_norm (z-(y:ℂ)*I)).trans_lt hnorm
    simp only [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,abs_lt] at him
    change 0 < z.im
    linarith [him.1]
  have hnorm : ‖I-(y:ℂ)*I‖ = y-1 := by
    have heq : I-(y:ℂ)*I = (((1-y:ℝ):ℂ))*I := by push_cast;ring
    rw [heq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith : 1-y ≤ 0)]
    ring
  have hI : I ∈ ball ((y:ℂ)*I) y := by
    rw [mem_ball_iff_norm,hnorm]
    linarith
  have hc := ((hu.mono hball).harnack_inequality_center
    (fun z hz => hnonneg z (hball hz)) hI).2
  rw [hnorm] at hc
  have hfactor : (y+(y-1))/(y-(y-1)) = 2*y-1 := by
    have hden : y-(y-1) = 1 := by ring
    rw [hden,div_one]
    ring
  rw [hfactor] at hc
  have hcenter := hnonneg ((y:ℂ)*I) (by simpa using hypos)
  nlinarith

#print axioms harmonic_upper_ray_harnack

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem harmonicOnNhd_square_finiteDenjoyGreen {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (p:ℂ) ∈ D.unboundedDenjoyDomain) :
    HarmonicOnNhd (fun w : ℂ => D.finiteDenjoyGreen p (w^2)) upperHalfPlaneSet := by
  intro w hw
  have hne : w^2 ≠ (p:ℂ) := by
    intro heq
    have him : (w^2).im = 0 := by rw [heq];simp
    have hre : 0 ≤ (w^2).re := by rw [heq];simpa using hp0
    have hwim : 0 < w.im := hw
    simp only [pow_two,Complex.mul_im,Complex.mul_re] at him hre
    have hwre : w.re = 0 := by nlinarith
    rw [hwre] at hre
    nlinarith
  exact harmonicAt_comp_analyticAt
    (D.harmonicOnNhd_finiteDenjoyGreen hp (w^2) ⟨D.square_mem_denjoy hw,hne⟩)
    (by fun_prop)

theorem finiteDenjoyGreen_negative_one_le_four_martin {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (p:ℂ) ∈ D.unboundedDenjoyDomain) :
    D.finiteDenjoyGreen (-1) (p:ℂ) ≤ 4*D.finiteMartin (p:ℂ) := by
  have hneg (y : ℝ) (hy : 0 < y) : ((-(y^2):ℝ):ℂ) ∈ D.unboundedDenjoyDomain := by
    intro h
    have hnonneg : 0 ≤ -(y^2) := h.2.1
    nlinarith [sq_pos_of_pos hy]
  have hnegone : ((-1:ℝ):ℂ) ∈ D.unboundedDenjoyDomain := by
    simpa using hneg 1 (by norm_num)
  have hlim := (D.tendsto_scaled_finiteDenjoyGreen (p:ℂ)).const_mul 4
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have h := harmonic_upper_ray_harnack (D.harmonicOnNhd_square_finiteDenjoyGreen hp0 hp)
    (fun w _ => D.finiteDenjoyGreen_nonneg hp (w^2)) hy
  have hsquare : ((y:ℂ)*I)^2 = ((-(y^2):ℝ):ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [Complex.I_sq,hsquare] at h
  have hminus : (-1:ℂ) = ((-1:ℝ):ℂ) := by norm_num
  rw [hminus,D.finiteDenjoyGreen_symm hp hnegone,
    D.finiteDenjoyGreen_symm hp (hneg y (zero_lt_one.trans_le hy))] at h
  nlinarith

theorem sum_finite_critical_green_le_four_heights :
    (∑j : Fin N,D.finiteDenjoyGreen (-1) (D.criticalRoot j:ℂ)) ≤
      4*(∑j : Fin N,D.finiteSlitHeight j) := by
  calc
    _ ≤ ∑j : Fin N,4*D.finiteMartin (D.criticalRoot j:ℂ) := by
      apply Finset.sum_le_sum
      intro j _
      have hgap := D.criticalRoot_mem j
      apply D.finiteDenjoyGreen_negative_one_le_four_martin
        ((D.left_pos j).trans hgap.1).le
      intro hcarrier
      exact hcarrier.2.2 (mem_iUnion.mpr ⟨j,hgap⟩)
    _ = _ := by
      simp only [D.finiteMartin_criticalRoot_eq_height,Finset.mul_sum]

#print axioms harmonicOnNhd_square_finiteDenjoyGreen
#print axioms finiteDenjoyGreen_negative_one_le_four_martin
#print axioms sum_finite_critical_green_le_four_heights

end Cantor.InverseSpectral.Realization.FiniteGapData
