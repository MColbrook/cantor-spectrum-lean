module

public import Cantor.InverseSpectral.Realization.Boundary.ImaginaryNormalLimit
public import Cantor.InverseSpectral.Realization.Boundary.FiniteGapContinuation
public import Cantor.InverseSpectral.Realization.Boundary.ActualSlits

/-! # Genuine convergence of retained finite slit bases

Finite vertical Schwarz reflections retain the actual slit-base constants.
Their imaginary parts are the actual finite Martin functions, whose
all-plane locally uniform convergence is already proved. The actual
interior spectral-map convergence and the proved imaginary-part criterion
therefore give convergence at each real interior gap point. This proves
the retained bases converge, without assuming boundary-map convergence or
an artificial uniform boundary modulus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators

def extendedSlitBase (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (n j : ℕ) : ℝ :=
  if h : j<n then (D n).finiteSlitBase (labels n ⟨j,h⟩) else 0

theorem extendedSlitBase_eq (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    {n j : ℕ} (hj : j<n) :
    extendedSlitBase D labels n j=(D n).finiteSlitBase (labels n ⟨j,hj⟩) := by
  simp only [extendedSlitBase,dif_pos hj]

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
  (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv

theorem tendsto_extendedSlitBase_at_gap_point (j : ℕ) {x : ℝ} (hx : x∈(enum j).carrier) :
    Tendsto (fun n => extendedSlitBase D labels (s n) j) atTop
      (𝓝 (spectralLimitExtension Theta (x:ℂ)).re) := by
  let R : ℝ := min (x-(enum j).left) ((enum j).right-x)/2
  have hR : 0<R := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hball : ball (x:ℂ) R⊆{z : ℂ | z.re∈(enum j).carrier} := by
    intro z hz
    have hn : ‖z-(x:ℂ)‖<R := by simpa only [mem_ball,dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z-(x:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hre
    have hRa : 2*R≤x-(enum j).left := by dsimp only [R];linarith [min_le_left (x-(enum j).left) ((enum j).right-x)]
    have hRb : 2*R≤(enum j).right-x := by dsimp only [R];linarith [min_le_right (x-(enum j).left) ((enum j).right-x)]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨A,hA,hmatch,him,u,hu⟩ := exists_actual_spectral_gap_continuation enum D labels ha hb hG
    hE hmin hU hs hTheta hconv j
  let f : ℕ→ℂ→ℂ := fun n => if hn : j<s n then
    (D (s n)).finiteGapContinuation (labels (s n) ⟨j,hn⟩) else fun _ => 0
  have hf : ∀n,DifferentiableOn ℂ (f n) (ball (x:ℂ) R) := by
    intro n
    by_cases hn : j<s n
    · simp only [f,dif_pos hn]
      apply ((D (s n)).differentiableOn_finiteGapContinuation _).mono
      intro z hz
      simpa only [ha,hb] using hball hz
    · simpa only [f,dif_neg hn] using differentiableOn_const (0:ℂ)
  have hM := tendstoLocallyUniformly_finiteMartin_infiniteMartin enum D labels ha hb hG
    hE hmin hU hk hk1 hden
  have hMu : TendstoUniformlyOn (fun n => (D n).finiteMartin) (infiniteMartin D) atTop
      (closedBall (x:ℂ) R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      hM.tendstoLocallyUniformlyOn
  have hretain : ∀ᶠn in atTop,j<s n := hs.tendsto_atTop.eventually (eventually_gt_atTop j)
  have hsmall : ∀δ : ℝ,0<δ → ∀ᶠn in atTop,∀z∈ball (x:ℂ) R,|(f n z-A z).im|≤δ := by
    intro δ hδ
    have hevent := hs.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hMu δ hδ)
    filter_upwards [hretain,hevent] with n hn hMn z hz
    have hdiff := (hMn z (ball_subset_closedBall hz)).le
    simpa only [f,dif_pos hn,Complex.sub_im,FiniteGapData.finiteGapContinuation_im,
      him (hball hz),Real.dist_eq,abs_sub_comm] using hdiff
  let w : ℂ := (x:ℂ)+(R/2:ℝ)*I
  have hwball : w∈ball (x:ℂ) R := by
    rw [mem_ball,dist_eq_norm]
    simp only [w,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      norm_I,mul_one,abs_of_pos (half_pos hR)]
    linarith
  have hwH : 0<w.im := by simpa only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
    Complex.ofReal_re,zero_add] using half_pos hR
  have hanchor : Tendsto (fun n => f n w) atTop (𝓝 (A w)) := by
    have hlim := hconv.tendsto_at hwH
    rw [←hmatch ⟨hball hwball,hwH⟩] at hlim
    apply hlim.congr'
    filter_upwards [hretain] with n hn
    simp only [f,dif_pos hn,(D (s n)).finiteGapContinuation_upper _ hwH]
  have hcenter := tendsto_center_of_imaginary_convergence hR hf (hA.differentiableOn.mono hball)
    hsmall hanchor
  have hxU : (x:ℂ)∈{z : ℂ | z.re∈(enum j).carrier} := by simpa using hx
  have hbase : (spectralLimitExtension Theta (x:ℂ)).re=u := by
    have heq := tendsto_nhds_unique
      (tendsto_actual_spectralLimitExtension_real enum D labels ha hb hG hE hmin hU hk hk1 hden
        hs hTheta hconv x)
      (tendsto_spectral_gap_boundary_of_continuation hA hmatch him hu hx)
    simpa only [spectralGapBoundary,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using congrArg Complex.re heq
  have hlim : Tendsto (fun n => (f n (x:ℂ)).re) atTop (𝓝 u) := by
    simpa only [hu x hx,RCLike.re_eq_complex_re] using hcenter.re
  rw [hbase]
  apply hlim.congr'
  filter_upwards [hretain] with n hn
  simp only [f,dif_pos hn,extendedSlitBase_eq D labels hn]
  apply (D (s n)).finiteGapContinuation_real_re
  simpa only [ha,hb] using Ioo_subset_Icc_self hx

theorem tendsto_extendedSlitBase {c : ℕ→ℝ}
    (hc : ∀j,c j∈Ioo (enum j).left (enum j).right) (j : ℕ) :
    Tendsto (fun n => extendedSlitBase D labels (s n) j) atTop
      (𝓝 (infiniteSlitBase Theta c j)) :=
  tendsto_extendedSlitBase_at_gap_point enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv j (hc j)

#print axioms extendedSlitBase_eq
#print axioms tendsto_extendedSlitBase_at_gap_point
#print axioms tendsto_extendedSlitBase

end Cantor.InverseSpectral.Realization.Boundary
