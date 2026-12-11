module

public import Cantor.InverseSpectral.InfiniteAbel.GreenGapPeriodAllPoles
public import Cantor.InverseSpectral.InfiniteAbel.SlitBranchLimits
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenLog

/-! # Actual full Green-factor branches at a common gap radius

The contour genuinely avoids the carrier and pole, including endpoint
divisor nodes. The proved nonzero slit limits and exact common-radius
Green period give its literal one-sided branch multiplier. No character
or boundary limit is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

theorem sphere_gap_radius_avoids_carrier_pole {E : Set ℝ} (hmin : IsLeast E 0)
    (g : ComplementaryGap E) {p r : ℝ} (hp0 : 0≤p) (hr : r∈g.carrier) (hpr : p≠r) :
    sphere (0 : ℂ) r⊆(realCarrier E)ᶜ\{(p : ℂ)} := by
  intro z hz
  have hnorm : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
  refine ⟨?_,?_⟩
  · intro h
    have hzr : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [h.1])
    have hre : z.re=r := by
      rw [hzr,Complex.norm_real,Real.norm_of_nonneg (hmin.2 h.2)] at hnorm
      exact hnorm
    exact g.not_mem (hre.symm ▸ hr) h.2
  · intro h
    change z=(p : ℂ) at h
    exact hpr (by simpa only [h,Complex.norm_real,Real.norm_of_nonneg hp0] using hnorm)

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem exists_actual_gap_green_factor_transition (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hr : r∈(enum k).carrier) (hpr : p≠r) :
    let hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
    ∃a b : ℂ,a≠0 ∧ b≠0 ∧
      Tendsto (fun z=>Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0 z))
        (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (fun z=>Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0 z))
        (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b=a*Complex.exp (2*Real.pi*I*
        ((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
          (if p<r then (1 : ℝ) else 0)-1)) := by
  dsimp only []
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
  have hSphere := sphere_gap_radius_avoids_carrier_pole hmin (enum k) hp0 hr hpr
  have hG : ∀z∈sphere (0 : ℂ) r,HarmonicAt (originalDenjoyGreen D p) z := by
    by_cases hp : p∈E
    · have hzero : originalDenjoyGreen D p=(fun _ : ℂ=>0) :=
        funext (fun z=>originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp z)
      rw [hzero]
      exact fun z _=>harmonicAt_const 0
    · have hH := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0
        (show (p : ℂ)∈(realCarrier E)ᶜ from fun h=>hp h.2)
      exact fun z hz=>hH z (hSphere hz)
  have hL := negativeBaseGreenLog_spec enum D labels ha hb hE hmin hU hk hden0 p hp0
  obtain ⟨a,b,ha0,hb0,hplus,hminus,htrans⟩ := exists_nonzero_slit_limits_and_transport
    (lt_of_le_of_lt (hmin.2 (enum k).left_mem) hr.1) hG hL.1 hL.2.1
  refine ⟨a,b,ha0,hb0,hplus,hminus,?_⟩
  rw [greenCircleTransport_two_pi,
    actual_green_circle_period_at_gap_radius_all_poles enum D labels ha hb hE hmin hU hk hk1 hden k hp0 hr hpr] at htrans
  exact htrans

#print axioms sphere_gap_radius_avoids_carrier_pole
#print axioms exists_actual_gap_green_factor_transition

end Cantor.InverseSpectral.InfiniteAbel
