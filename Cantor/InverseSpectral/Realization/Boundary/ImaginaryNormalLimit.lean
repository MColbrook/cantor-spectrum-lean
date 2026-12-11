module

public import Cantor.InverseSpectral.Realization.Boundary.HarmonicContinuation
public import TauCeti.Analysis.Complex.BorelCaratheodory

/-! # Actual boundary convergence from harmonic imaginary-part convergence

A single Borel--Carathéodory estimate, normalized at the centre of a
disc, controls the complex increment by the uniform imaginary-part
error. Convergence at one genuine interior anchor then proves convergence
at the real centre. This is the analytic bridge needed for convergence
of retained finite slit bases; no boundary convergence is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Metric Set
open scoped Topology

theorem norm_center_le_anchor_of_imaginary_bound {f g : ℂ→ℂ} {c : ℂ} {R δ : ℝ}
    (hR : 0<R) (hδ : 0<δ) (hf : DifferentiableOn ℂ f (ball c R))
    (hg : DifferentiableOn ℂ g (ball c R))
    (hbound : ∀z∈ball c R,|(f z-g z).im|≤δ) :
    ‖f c-g c‖≤‖f (c+(R/2:ℝ)*I)-g (c+(R/2:ℝ)*I)‖+4*δ := by
  let H : ℂ→ℂ := fun z => f z-g z
  let v : ℂ→ℂ := fun z => -I*(H (z+c)-H c)
  let w : ℂ := c+(R/2:ℝ)*I
  let a : ℂ := (R/2:ℝ)*I
  have hw : ‖a‖=R/2 := by
    simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      norm_I,mul_one,abs_of_pos (half_pos hR)]
  have hwball : a∈ball 0 R := by rw [mem_ball,dist_zero_right,hw];linarith
  have hcball : c∈ball c R := mem_ball_self hR
  have htrans : MapsTo (fun z : ℂ => z+c) (ball 0 R) (ball c R) := by
    intro z hz
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
  have hv : DifferentiableOn ℂ v (ball 0 R) :=
    (differentiableOn_const (-I)).mul
      (((hf.sub hg).comp (differentiableOn_id.add_const c) htrans).sub_const (H c))
  have hvc : v 0=0 := by simp [v]
  have hre : MapsTo v (ball 0 R) {z : ℂ | z.re≤2*δ} := by
    intro z hz
    have hz' := hbound (z+c) (htrans hz)
    have hc' := hbound c hcball
    change (-I*(H (z+c)-H c)).re≤2*δ
    have heq : (-I*(H (z+c)-H c)).re=(H (z+c)-H c).im := by simp [Complex.mul_re]
    rw [heq,Complex.sub_im]
    dsimp only [H]
    linarith [(abs_le.mp hz').2,(abs_le.mp hc').1]
  have hbc := Complex.borelCaratheodory (mul_pos two_pos hδ) hv hre hR hwball
  have hcoef : 2*(2*δ)*(R/2)/(R-R/2)=4*δ := by field_simp;ring
  rw [hvc,norm_zero,zero_mul,zero_div,add_zero,hw,hcoef] at hbc
  have hinc : ‖H w-H c‖≤4*δ := by
    simpa only [v,w,a,add_comm,norm_mul,norm_neg,norm_I,one_mul] using hbc
  calc
    ‖f c-g c‖=‖H w-(H w-H c)‖ := by congr 1;dsimp only [H];ring
    _≤‖H w‖+‖H w-H c‖ := norm_sub_le _ _
    _≤‖H w‖+4*δ := by linarith

theorem tendsto_center_of_imaginary_convergence {f : ℕ→ℂ→ℂ} {g : ℂ→ℂ}
    {c : ℂ} {R : ℝ} (hR : 0<R)
    (hf : ∀n,DifferentiableOn ℂ (f n) (ball c R))
    (hg : DifferentiableOn ℂ g (ball c R))
    (him : ∀δ : ℝ,0<δ → ∀ᶠn in atTop,∀z∈ball c R,|(f n z-g z).im|≤δ)
    (hanchor : Tendsto (fun n => f n (c+(R/2:ℝ)*I)) atTop
      (𝓝 (g (c+(R/2:ℝ)*I)))) :
    Tendsto (fun n => f n c) atTop (𝓝 (g c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ha := (Metric.tendsto_nhds.mp hanchor) (ε/2) (half_pos hε)
  filter_upwards [him (ε/8) (by positivity),ha] with n hn hna
  have hbound := norm_center_le_anchor_of_imaginary_bound hR (by positivity : 0<ε/8)
    (hf n) hg hn
  rw [dist_eq_norm] at hna ⊢
  linarith

#print axioms norm_center_le_anchor_of_imaginary_bound
#print axioms tendsto_center_of_imaginary_convergence

end Cantor.InverseSpectral.Realization.Boundary
