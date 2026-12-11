module

public import Cantor.InverseSpectral.Comb.Symmetric.SlitSideNeighborhood
public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitAxisPreimages
public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitCornerGeometry

/-! # An actual finite inverse has a uniform modulus on either open slit side

All real boundary limits in the straightened side-disc are constructed
from genuine finite half-gap preimages and the already proved oriented
inverse theorem. Reflection therefore gives a modulus at the actual
physical point. The quantitative interior bound is supplied separately
by the genuine physical-budget estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

def slitSideTarget (j : Fin N) (t : ℝ) (left : Bool) (z : ℂ) : ℂ :=
  (D.finiteSlitBase j:ℂ)+(t:ℂ)*I+(if left then I else -I)*z

theorem slitSideTarget_real_axis (j : Fin N) (t : ℝ) (left : Bool) {z : ℂ}
    (hzi : z.im=0) :
    D.slitSideTarget j t left z=(D.finiteSlitBase j:ℂ)+
      ((t+(if left then z.re else -z.re):ℝ):ℂ)*I := by
  cases left <;> apply Complex.ext <;> simp [slitSideTarget,Complex.mul_re,Complex.mul_im,hzi]

theorem slitSideTarget_mapsTo_side (j : Fin N) (t : ℝ) (left : Bool) (R : ℝ) :
    MapsTo (D.slitSideTarget j t left) {z : ℂ|‖z‖<R ∧ 0<z.im}
      (if left then {w : ℂ|w.re<D.finiteSlitBase j}
        else {w : ℂ|D.finiteSlitBase j<w.re}) := by
  cases left <;> intro z hz <;> change _ < _ <;>
    simp only [slitSideTarget,Bool.false_eq_true,if_false,if_true,Complex.add_re,
      Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_re,
      Complex.neg_im,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,
      zero_sub,neg_zero,add_zero,neg_mul,neg_neg] <;> linarith [hz.2]

theorem actual_slitSide_inverse_modulus (j : Fin N) (t : ℝ) (left : Bool)
    {R M x : ℝ} (hR : 0<R) (hRt : R<t) (hRh : R<D.finiteSlitHeight j-t)
    (hmap : MapsTo (D.slitSideTarget j t left) {z : ℂ|‖z‖<R ∧ 0<z.im} D.finiteCombData.domain)
    (hbound : ∀z : ℂ,‖z‖<R → 0<z.im →
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet (D.slitSideTarget j t left z)‖≤M)
    (hx : if left then x∈Ioo (D.left j) (D.criticalRoot j)
      else x∈Ioo (D.criticalRoot j) (D.right j))
    (hval : D.finiteQuasimomentumExtension (x:ℂ)=(D.finiteSlitBase j:ℂ)+(t:ℂ)*I) :
    ∀z : ℂ,‖z‖<R → 0<z.im →
      ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet
        (D.slitSideTarget j t left z)-(x:ℂ)‖≤(2*M/R)*‖z‖ := by
  let T := D.slitSideTarget j t left
  let U : Set ℂ := {z | ‖z‖<R ∧ 0<z.im}
  let inv := invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet
  have hTc : Continuous T := by unfold T slitSideTarget;fun_prop
  have hTd : DifferentiableOn ℂ T U := by
    exact (differentiableOn_id.const_mul (if left then I else -I)).const_add
      ((D.finiteSlitBase j:ℂ)+(t:ℂ)*I)
  have hInvd : DifferentiableOn ℂ inv D.finiteCombData.domain :=
    (DifferentiableOn.invFunOn
      (fun z hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet D.finiteQuasimomentumExtension_bijOn.injOn).mono
        D.finiteQuasimomentumExtension_bijOn.surjOn
  have haxis (z : ℂ) (hzn : ‖z‖<R) (_hz0 : z≠0) (hzi : z.im=0) :
      ∃v : ℝ,Tendsto (inv ∘ T) (𝓝[U] z) (𝓝 (v:ℂ)) := by
    let s : ℝ := t+(if left then z.re else -z.re)
    have hs : 0<s ∧ s<D.finiteSlitHeight j := by
      have hre := abs_le.mp (Complex.abs_re_le_norm z)
      cases left <;> dsimp [s] <;> constructor <;> linarith [hre.1,hre.2]
    have heq : T z=(D.finiteSlitBase j:ℂ)+(s:ℂ)*I := D.slitSideTarget_real_axis j t left hzi
    cases hl : left
    · obtain ⟨v,hv,hvval⟩ := D.exists_right_half_gap_slit_preimage j hs.1 hs.2
      refine ⟨v,?_⟩
      have hlim := D.tendsto_actual_inverse_right_half_gap j hv
      rw [hvval,←heq] at hlim
      apply tendsto_comp_from_within hTc _ hlim
      simpa [T,U,hl] using D.slitSideTarget_mapsTo_side j t left R
    · obtain ⟨v,hv,hvval⟩ := D.exists_left_half_gap_slit_preimage j hs.1 hs.2
      refine ⟨v,?_⟩
      have hlim := D.tendsto_actual_inverse_left_half_gap j hv
      rw [hvval,←heq] at hlim
      apply tendsto_comp_from_within hTc _ hlim
      simpa [T,U,hl] using D.slitSideTarget_mapsTo_side j t left R
  have hlim : Tendsto (inv ∘ T) (𝓝[U] (0:ℂ)) (𝓝 (x:ℂ)) := by
    have heq : T 0=D.finiteQuasimomentumExtension (x:ℂ) := by simp [T,slitSideTarget,hval]
    cases hl : left
    · have hlim := D.tendsto_actual_inverse_right_half_gap j (by simpa [hl] using hx)
      rw [←heq] at hlim
      apply tendsto_comp_from_within hTc _ hlim
      simpa [T,U,hl] using D.slitSideTarget_mapsTo_side j t left R
    · have hlim := D.tendsto_actual_inverse_left_half_gap j (by simpa [hl] using hx)
      rw [←heq] at hlim
      apply tendsto_comp_from_within hTc _ hlim
      simpa [T,U,hl] using D.slitSideTarget_mapsTo_side j t left R
  exact halfDisk_inverse_modulus_of_actual_limit hR (hInvd.comp hTd hmap) haxis hbound hlim

#print axioms slitSideTarget_real_axis
#print axioms slitSideTarget_mapsTo_side
#print axioms actual_slitSide_inverse_modulus

end Cantor.InverseSpectral.Realization.FiniteGapData
