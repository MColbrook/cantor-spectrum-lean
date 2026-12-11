module

public import Cantor.InverseSpectral.Comb.Symmetric.FiniteSlitSideModulus
public import Cantor.InverseSpectral.Comb.QuadrantInverseBudget
public import Cantor.InverseSpectral.Comb.VaryingFinite.InverseAtImage

/-! # Convergence of actual physical points on a retained positive-height slit

The common target half-disc comes from the actual infinite comb. Genuine
finite inverse limits, physical-budget bounds and actual side reflection
give convergence at the slit itself. Neither convergence of physical
endpoints nor a density bound for corrected spectra is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem tendsto_physical_slit_side_points {J : Type*} [Countable J] (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) (i : ∀n,Fin (k n)) (j : J)
    {G t : ℝ} {left : Bool} {A : ℂ → ℂ} {x : ℝ} {v : ℕ → ℝ}
    (ht : 0<t) (hth : t<Q.height j)
    (hbase : ∀n,(D n).finiteSlitBase (i n)=Q.position j)
    (hheight : ∀n,(D n).finiteSlitHeight (i n)=Q.height j)
    (hcover : ∀n,Q.domain⊆(D n).finiteCombData.domain)
    (hG : ∀n,(∑l : Fin (k n),((D n).right l-(D n).left l))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet Q.domain)
    (hside : Tendsto (invFunOn A upperHalfPlaneSet)
      (𝓝[if left then {w : ℂ|w.re<Q.position j} else {w : ℂ|Q.position j<w.re}]
        ((Q.position j:ℂ)+(t:ℂ)*I)) (𝓝 (x:ℂ)))
    (hv : ∀n,if left then v n∈Ioo ((D n).left (i n)) ((D n).criticalRoot (i n))
      else v n∈Ioo ((D n).criticalRoot (i n)) ((D n).right (i n)))
    (hvval : ∀n,(D n).finiteQuasimomentumExtension (v n:ℂ)=
      (Q.position j:ℂ)+(t:ℂ)*I) :
    Tendsto v atTop (𝓝 x) := by
  obtain ⟨R,hR,hRu,hRt,hRh,hleft,hright⟩ :=
    Q.exists_positive_height_slit_side_neighborhood j ht hth
  let T : ℂ → ℂ := fun z => (Q.position j:ℂ)+(t:ℂ)*I+(if left then I else -I)*z
  let U : Set ℂ := {z | ‖z‖<R ∧ 0<z.im}
  have hTeq (n : ℕ) : (D n).slitSideTarget (i n) t left=T := by
    funext z
    simp only [FiniteGapData.slitSideTarget,T,hbase]
  have hmap : MapsTo T U Q.domain := by
    cases left
    · simpa only [T,Bool.false_eq_true,if_false,neg_mul,sub_eq_add_neg] using hright
    · simpa only [T,if_true] using hleft
  have hsideT : MapsTo T U
      (if left then {w : ℂ|w.re<Q.position j} else {w : ℂ|Q.position j<w.re}) := by
    have h := (D 0).slitSideTarget_mapsTo_side (i 0) t left R
    simpa only [hTeq,hbase] using h
  have hTc : Continuous T := by dsimp only [T];fun_prop
  have hlim : Tendsto (invFunOn A upperHalfPlaneSet ∘ T) (𝓝[U] (0:ℂ)) (𝓝 (x:ℂ)) := by
    have hT0 : T 0=(Q.position j:ℂ)+(t:ℂ)*I := by simp [T]
    have hs : Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[if left then
        {w : ℂ|w.re<Q.position j} else {w : ℂ|Q.position j<w.re}] (T 0)) (𝓝 (x:ℂ)) := by
      rwa [hT0]
    exact tendsto_comp_from_within hTc hsideT hs
  have hnc : ∀a,¬∀z∈upperHalfPlaneSet,A z=a := by
    intro a ha
    have he := hAb.injOn (by simp : I∈upperHalfPlaneSet)
      (by norm_num : (2:ℂ)*I∈upperHalfPlaneSet)
      ((ha I (by simp)).trans (ha ((2:ℂ)*I) (by norm_num)).symm)
    have hi := congrArg Complex.im he
    norm_num at hi
  have hpoint (z : ℂ) (hzn : ‖z‖<R) (hzi : 0<z.im) :
      Tendsto (fun n => invFunOn (D n).finiteQuasimomentumExtension upperHalfPlaneSet (T z))
        atTop (𝓝 (invFunOn A upperHalfPlaneSet (T z))) := by
    have hmem := hmap ⟨hzn,hzi⟩
    have hsource := hAb.surjOn.mapsTo_invFunOn hmem
    have h := tendsto_inverse_at_limit_image
      (fun n z hz => ((D n).hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
      (fun n => (D n).finiteQuasimomentumExtension_bijOn.injOn) hconv hnc hsource
    rwa [hAb.surjOn.rightInvOn_invFunOn hmem] at h
  let M : ℝ := (2*(Q.position j+t+R)+Real.sqrt G)^2
  have hbound (n : ℕ) (z : ℂ) (hzn : ‖z‖<R) (hzi : 0<z.im) :
      ‖invFunOn (D n).finiteQuasimomentumExtension upperHalfPlaneSet (T z)‖≤M := by
    have hb := (D n).norm_actual_inverse_le_of_gap_budget (hG n) (hcover n (hmap ⟨hzn,hzi⟩))
    have htarget : ‖T z‖≤Q.position j+t+R := by
      have h := (norm_add_le ((Q.position j:ℂ)+(t:ℂ)*I) ((if left then I else -I)*z)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      have hn : ‖(if left then I else -I : ℂ)‖=1 := by cases left <;> simp
      simp only [T,norm_mul,hn,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Q.position_pos j),abs_of_pos ht,norm_I,mul_one] at h ⊢
      linarith
    have hlo : 0≤2*‖T z‖+Real.sqrt G := by positivity
    have hhi : 2*‖T z‖+Real.sqrt G≤2*(Q.position j+t+R)+Real.sqrt G := by linarith
    exact hb.trans (pow_le_pow_left₀ hlo hhi 2)
  have hmod (n : ℕ) (z : ℂ) (hzn : ‖z‖<R) (hzi : 0<z.im) :
      ‖invFunOn (D n).finiteQuasimomentumExtension upperHalfPlaneSet (T z)-(v n:ℂ)‖≤
        (2*M/R)*‖z‖ := by
    have h := (D n).actual_slitSide_inverse_modulus (i n) t left hR hRt
      (by simpa only [hheight] using hRh)
      (by rw [hTeq];exact fun z hz => hcover n (hmap hz))
      (by simpa only [hTeq] using hbound n) (hv n)
      (by simpa only [hbase] using hvval n) z hzn hzi
    simpa only [hTeq] using h
  have hvalues := tendsto_values_of_common_halfDisk_modulus hR hpoint hmod hlim
  have hreal := hvalues.re
  simpa only [Complex.ofReal_re,RCLike.re_eq_complex_re] using hreal

#print axioms tendsto_physical_slit_side_points

end Cantor.InverseSpectral.Comb
