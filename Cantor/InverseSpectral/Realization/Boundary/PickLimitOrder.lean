module

public import Cantor.InverseSpectral.Realization.Boundary.PickReflection
public import Cantor.InverseSpectral.Realization.InfinitePickLimit

/-! # Actual strip bounds and horizontal order of constructed Pick limits

The uniform upper imaginary bound is extended to the symmetry axis by
continuity and to the left half-plane by the proved reflection identity.
Pointwise consequences of locally uniform convergence then preserve all
inequalities and the reflection identity. No order property of the limit
is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane
open scoped ComplexConjugate Topology BigOperators

theorem finitePickLift_im_le_uniform_global {N : ℕ} (D : FiniteGapData N) {G : ℝ}
    (hG : (∑j : Fin N,(D.right j-D.left j))≤G) {w : ℂ} (hw : 0<w.im) :
    (D.finitePickLift w).im≤w.im+1+G/2 := by
  rcases lt_trichotomy w.re 0 with hre | hre | hre
  · have hb := D.finitePickLift_im_le_uniform hG
      (w := -conj w) (by simpa using hre) (by simpa using hw)
    simpa [D.finitePickLift_reflection] using hb
  · have hp : Tendsto (fun t : ℝ => (t:ℂ)+(w.im:ℂ)*I)
        (𝓝[>] 0) (𝓝 w) := by
      have ht := (Complex.continuous_ofReal.tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      have heq : (w.im:ℂ)*I=w := by apply Complex.ext <;> simp [hre]
      simpa only [Complex.ofReal_zero,zero_add,heq] using ht.add_const ((w.im:ℂ)*I)
    have hf := ((D.differentiableOn_finitePickLift.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)).continuousAt.tendsto.comp hp).im
    apply le_of_tendsto hf
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using D.finitePickLift_im_le_uniform hG
      (w := (t:ℂ)+(w.im:ℂ)*I) (by simpa using ht) (by simpa using hw)
  · exact D.finitePickLift_im_le_uniform hG hre hw

#print axioms finitePickLift_im_le_uniform_global

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane
open scoped ComplexConjugate Topology BigOperators

variable {k : ℕ→ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ→ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)

include D hconv

theorem pick_limit_reflection {w : ℂ} (hw : 0<w.im) :
    F (-conj w)= -conj (F w) := by
  have hrw : 0<(-conj w).im := by simpa using hw
  apply tendsto_nhds_unique (hconv.tendsto_at hrw)
  exact (((continuous_neg.comp continuous_star).tendsto (F w)).comp
    (hconv.tendsto_at hw)).congr' (Eventually.of_forall (fun n =>
      ((D n).finitePickLift_reflection w).symm))

theorem monotone_pick_limit_re_horizontal {y : ℝ} (hy : 0<y) :
    Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re) := by
  intro a b hab
  have ha : 0<((a:ℂ)+(y:ℂ)*I).im := by simpa using hy
  have hb : 0<((b:ℂ)+(y:ℂ)*I).im := by simpa using hy
  have hle := le_of_tendsto_of_tendsto (hconv.tendsto_at ha).re
    (hconv.tendsto_at hb).re (Eventually.of_forall (fun n =>
      (D n).monotone_horizontalPickReal hy hab))
  simpa only [RCLike.re_eq_complex_re] using! hle

theorem pick_limit_im_strip {G : ℝ}
    (hG : ∀n,(∑j : Fin (k n),((D n).right j-(D n).left j))≤G)
    {w : ℂ} (hw : 0<w.im) :
    w.im≤(F w).im ∧ (F w).im≤w.im+(1+G/2) := by
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at hw).im
      (Eventually.of_forall (fun n => (D n).finitePickLift_im_ge hw))
  · have hu := le_of_tendsto (hconv.tendsto_at hw).im
      (Eventually.of_forall (fun n => (D n).finitePickLift_im_le_uniform_global (hG n) hw))
    simpa only [add_assoc] using! hu

#print axioms pick_limit_reflection
#print axioms monotone_pick_limit_re_horizontal
#print axioms pick_limit_im_strip

end Cantor.InverseSpectral.Realization.Boundary
