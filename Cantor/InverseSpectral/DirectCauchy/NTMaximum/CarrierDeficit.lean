module

public import Cantor.InverseSpectral.DirectCauchy.NTMaximum.SubmeanDeficit

/-! # A genuine uniform deficit next to a homogeneous real carrier

The only analytic input beyond actual subharmonicity is the explicit
Poisson-complement estimate in the two half-planes, written using the
literal reflection of the lower half-plane into the upper half-plane.
It is a supporting implication: the separate horizontal-slice argument
must supply that estimate from nontangential traces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def upperFold (z : ℂ) : ℂ := ⟨z.re,|z.im|⟩

@[simp] theorem upperFold_im (z : ℂ) : (upperFold z).im=|z.im| := rfl

@[simp] theorem norm_upperFold_sub_real (z : ℂ) (x : ℝ) :
    ‖upperFold z-(x:ℂ)‖=‖z-(x:ℂ)‖ := by
  simp only [Complex.norm_def,Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,
    sub_zero,upperFold]
  congr 1
  nlinarith [sq_abs z.im]

theorem subharmonic_deficit_of_near_carrier
    {K : Set ℝ} (hK : MeasurableSet K) {u : ℂ→ℝ} {M kappa r : ℝ}
    {p : ℂ} {x : ℝ} (hr : 0<r) (hk : 0≤kappa) (hM : 0≤M)
    (hmass : kappa*r≤volume.real (K∩ball x r))
    (hpx : ‖p-(x:ℂ)‖=2*r)
    (hu : SubharmonicOn u (ball p r)) (huc : ContinuousOn u (closedBall p r))
    (hub : ∀z∈ball p r,u z≤M)
    (hpoisson : ∀z∈ball p r,z.im≠0 →
      u z≤M*(1-(∫t in K,upperHalfPlanePoissonKernel (upperFold z) t))) :
    u p≤(1-kappa/(1024*Real.pi))*M := by
  let q : ℂ := if 0≤p.im then p+((r/2:ℝ):ℂ)*I else p-((r/2:ℝ):ℂ)*I
  have hqp : ‖q-p‖=r/2 := by
    have heq : q-p=if 0≤p.im then ((r/2:ℝ):ℂ)*I else -(((r/2:ℝ):ℂ)*I) := by
      dsimp only [q]
      split_ifs <;> ring
    rw [heq]
    split_ifs <;> simp only [norm_neg,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
  have hcap (z : ℂ) (hz : z∈ball q (r/4)) : u z≤M-(kappa/(64*Real.pi))*M := by
    have hzq : ‖z-q‖<r/4 := by simpa only [mem_ball,dist_eq_norm] using hz
    have hzp : ‖z-p‖<r := by
      have hh := norm_add_le (z-q) (q-p)
      rw [sub_add_sub_cancel,hqp] at hh
      linarith
    have hzB : z∈ball p r := by simpa only [mem_ball,dist_eq_norm] using hzp
    have hzn : ‖z-(x:ℂ)‖≤3*r := by
      have hh := norm_add_le (z-p) (p-(x:ℂ))
      rw [sub_add_sub_cancel,hpx] at hh
      linarith
    have hheight : r/4≤|z.im| := by
      have habs : |z.im-q.im|<r/4 := by
        have hh : |z.im-q.im|≤‖z-q‖ := by simpa only [sub_im] using Complex.abs_im_le_norm (z-q)
        exact hh.trans_lt hzq
      by_cases hp : 0≤p.im
      · have hqi : q.im=p.im+r/2 := by simp [q,hp]
        have hh := (abs_lt.mp habs).1
        rw [hqi] at hh
        exact (by linarith : r/4≤z.im).trans (le_abs_self _)
      · have hqi : q.im=p.im-r/2 := by simp [q,hp]
        have hh := (abs_lt.mp habs).2
        rw [hqi] at hh
        exact (by linarith : r/4≤-z.im).trans (neg_le_abs _)
    have hz0 : z.im≠0 := by intro he;rw [he,abs_zero] at hheight;linarith
    have hmassz := carrier_poisson_mass_lower_of_near_carrier (z:=upperFold z) hK hr hk hmass
      (by simpa only [upperFold_im] using hheight)
      (by simpa only [norm_upperFold_sub_real] using hzn)
    have hineq := hpoisson z hzB hz0
    have hmul := mul_le_mul_of_nonneg_left hmassz hM
    nlinarith
  have hmain := subharmonic_centre_deficit_of_subball hr
    (show dist q p≤r/2 by rw [dist_eq_norm,hqp]) hu huc hub hcap
  convert hmain using 1 <;> ring

#print axioms norm_upperFold_sub_real
#print axioms subharmonic_deficit_of_near_carrier

end Cantor.InverseSpectral.DirectCauchy
