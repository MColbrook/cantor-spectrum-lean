module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenConjugation
public import Cantor.InverseSpectral.InfiniteAbel.AnalyticRealPartRigidity
public import TauCeti.Analysis.Complex.Conformal.Reflection.Basic

/-! # Exact conjugation of the actual normalized Green logarithm

The square chart proves connectedness of the actual slit plane. The
conjugate-reflected logarithm is genuinely holomorphic there, has the
same real part by actual Green conjugation, and has the same real value
at physical -1. The proved analytic real-part rigidity removes every
integer logarithmic ambiguity. No branch or reflection premise is added.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set UpperHalfPlane
open Cantor.Operators

theorem isPreconnected_slit_plane : IsPreconnected ((realRay 0 : Set ℂ)ᶜ) := by
  have himage : (fun w : ℂ=>w^2) '' upperHalfPlaneSet=(realRay 0)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact upper_square_not_mem_realRay hw
    · intro hz
      exact ⟨upperSlitRoot z,upperSlitRoot_mem_upper hz,upperSlitRoot_sq z⟩
  rw [←himage]
  exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image _ (continuous_id.pow 2).continuousOn

#print axioms isPreconnected_slit_plane

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem negativeBaseGreenLog_conj (p : ℝ) (hp0 : 0≤p) {z : ℂ} (hz : z∉realRay 0) :
    negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos
      (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)) p hp0 (conj z)=
    conj (negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos
      (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)) p hp0 z) := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  let L : ℂ→ℂ := negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos hden0 p hp0
  have hL := negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos hden0 p hp0
  have hsym : MapsTo (conj : ℂ→ℂ) (realRay 0)ᶜ (realRay 0)ᶜ := by
    intro w hw hc
    apply hw
    exact ⟨by simpa only [conj_im,neg_eq_zero] using hc.1,by simpa only [conj_re] using hc.2⟩
  have hLo : IsOpen ((realRay 0 : Set ℂ)ᶜ) := (isClosed_realRay 0).isOpen_compl
  have hLc : DifferentiableOn ℂ (fun w=>conj (L (conj w))) (realRay 0)ᶜ :=
    differentiableOn_conj_conj_of_symmetric hsym hL.1.differentiableOn
  have hre (w : ℂ) (hw : w∉realRay 0) : (conj (L (conj w))).re=(L w).re := by
    rw [conj_re,hL.2.1 (conj w) (hsym hw),hL.2.1 w hw,d.originalGreen_conj hE hmin hU]
  have hm : (-1 : ℂ)∉realRay 0 := by
    intro h
    have hr := h.2
    norm_num at hr
  have hbase : conj (L (conj (-1)))=L (-1) := by
    simp only [map_neg,map_one]
    dsimp only [L]
    rw [hL.2.2]
    simp only [conj_ofReal]
  have heq := analytic_eqOn_of_re_eq_and_base_eq hLo isPreconnected_slit_plane
    hLc hL.1.differentiableOn hre hm hbase hz
  simpa only [conj_conj] using congrArg (conj : ℂ→ℂ) heq

#print axioms negativeBaseGreenLog_conj

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
