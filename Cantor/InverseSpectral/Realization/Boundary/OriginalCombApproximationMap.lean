module

public import Cantor.InverseSpectral.Realization.Boundary.OriginalCombApproximation
public import Cantor.InverseSpectral.Realization.Boundary.InfiniteCombBoundary
public import Cantor.InverseSpectral.Realization.Boundary.ClosedProperness
public import Cantor.InverseSpectral.Comb.Connected
public import Cantor.Operators.ConformalImageCriterion

/-! # The original homogeneous spectrum constructs its genuine infinite comb map

All inputs are the manuscript's original hypotheses. The actual finite
Pick-limit strip/order prove properness, and the actual gap/axis images
give the entire comb boundary. The genuine proper-image theorem therefore
proves bijectivity onto the actual summable-height comb. The square-root
normalization is precisely the paper's negative spectral-ray limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Bornology Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

theorem exists_actual_original_comb_map_with_prefixes {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ∃enum : ℕ≃ComplementaryGap E,∃c : ℕ→ℝ,∃A : ℂ→ℂ,∃Pi : Comb.Data ℕ,
      (∀j,c j∈Ioo (enum j).left (enum j).right) ∧
      ContinuousOn A {z : ℂ|0≤z.im} ∧ DifferentiableOn ℂ A upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet,HasDerivAt A
        (infiniteCriticalDifferential (fun j => (enum j).left) (fun j => (enum j).right) c z) z) ∧
      BijOn A upperHalfPlaneSet Pi.domain ∧ A 0=0 ∧
      Tendsto A (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (cobounded ℂ) ∧
      Tendsto A (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (cobounded ℂ) ∧
      (∀x : ℝ,x≤0 → (A (x:ℂ)).re=0) ∧
      Monotone (fun x : ℝ => (A (x:ℂ)).re) ∧
      (∀x∈E,(A (x:ℂ)).im=0) ∧
      (∀j,Pi.position j=(A (c j:ℂ)).re) ∧
      (∀j,Pi.height j=(A (c j:ℂ)).im) ∧ (∀j,0<Pi.height j) ∧
      (∀j,(fun x : ℝ => A (x:ℂ)) '' Icc (enum j).left (enum j).right=
        {z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j}) ∧
      A '' frontier upperHalfPlaneSet=frontier Pi.domain ∧
      Tendsto (fun y : ℝ => A ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1) ∧
      ∃D : ∀n,FiniteGapData n,∃labels : ∀n,Fin n≃Fin n,∃s : ℕ→ℕ,∃Theta : ℂ→ℂ,
        (∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left) ∧
        (∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right) ∧ StrictMono s ∧
        (∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤∑'g : ComplementaryGap E,g.width) ∧
        TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet ∧
        A=spectralLimitExtension Theta ∧
        (∀j,Tendsto (fun n => extendedCriticalRoot D labels (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) ∧
        (∀j,Tendsto (fun n => extendedSlitBase D labels (s n) j) atTop (𝓝 (Pi.position j))) ∧
        (∀j,Tendsto (fun n => extendedSlitHeight enum D labels (s n) j) atTop (𝓝 (Pi.height j))) := by
  obtain ⟨enum,c,A,Pi,F,hc,hAc,hAd,hder,hinj,hzero,hnegative,hmono,hquad,hzeroE,
    hpos,hheight,hheightpos,hgaps,hnegativeRange,hnorm,hFd,hpull,hbound,href,hstrip,hhoriz,haxisValue,hprefix⟩ :=
      exists_actual_original_pick_geometry_with_prefixes hE hmin hU hkappa hden hgap
  have hgrowth := tendsto_spectral_real_boundary_atTop hAc hAd
    (fun z hz => (hquad z hz).1) hpull hbound hmono
  have hclosedEq : EqOn (closedPickExtension A) F upperHalfPlaneSet :=
    fun _ hw => closedPickExtension_eq_pick_limit hFd hpull haxisValue href hw
  have hproper := spectral_properness_of_actual_pick_order hAc hnegative hFd hclosedEq
    hpull hstrip hhoriz hgrowth
  have hnonneg (x : ℝ) : 0≤(A (x:ℂ)).re ∧ 0≤(A (x:ℂ)).im := by
    constructor
    · have hrot := Comb.im_nonneg_on_closed_of_im_pos (continuousOn_const.mul hAc)
        (F:=fun z => I*A z) (fun z hz => by simpa using (hquad z hz).1)
        (x:ℂ) (by simp)
      simpa using hrot
    · exact Comb.im_nonneg_on_closed_of_im_pos hAc
        (fun z hz => (hquad z hz).2) (x:ℂ) (by simp)
  have hrange := range_spectral_boundary_eq_comb enum Pi hE hmin hU hAc hzero hzeroE hgaps
    hnegative hnonneg hgrowth hnegativeRange
  have hfront := spectral_frontier_image enum Pi hE hmin hU hAc hzero hzeroE hgaps hrange
  have hmeet : (A '' upperHalfPlaneSet∩Pi.domain).Nonempty := by
    let B : ℝ := (∑'j : ℕ,Pi.height j)+1
    have hsum0 : (0:ℝ)≤∑'j : ℕ,Pi.height j := tsum_nonneg Pi.height_nonneg
    have hB : 0<B := by dsimp only [B];linarith
    let w : ℂ := (B:ℂ)+(B:ℂ)*I
    have hwre : 0<w.re := by simpa [w] using hB
    have hwim : 0<w.im := by simpa [w] using hB
    have hz : 0<(w^2).im := by
      simpa only [pow_two,Complex.mul_im] using
        add_pos (mul_pos hwre hwim) (mul_pos hwim hwre)
    have heq : A (w^2)=F w := by
      rw [hpull hz,Function.comp_apply,spectralPrincipalRoot_sq_of_re_pos hwre]
    refine ⟨A (w^2),⟨w^2,hz,rfl⟩,(hquad (w^2) hz).1,(hquad (w^2) hz).2,?_⟩
    intro j hj
    have hle : Pi.height j≤∑'i : ℕ,Pi.height i :=
      Pi.height_summable.le_tsum j (fun i _ => Pi.height_nonneg i)
    have hlo := (hstrip w hwim).1
    rw [←heq] at hlo
    have hwB : w.im=B := by simp [w]
    rw [hwB] at hlo
    dsimp only [B] at hlo
    linarith
  have hcClosure : ContinuousOn A (closure upperHalfPlaneSet) := by
    simpa only [Complex.closure_setOfPred_lt_im] using hAc
  have hbij := Cantor.Operators.bijOn_of_tendsto_cobounded_boundary_image
    isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected hAd hinj
    hcClosure hproper Pi.isOpen_domain Pi.isConnected_domain.isPreconnected hfront hmeet
  have hproperClosed : Tendsto A (cobounded ℂ⊓𝓟 {z : ℂ|0≤z.im}) (cobounded ℂ) := by
    simpa only [Complex.closure_setOfPred_lt_im] using tendsto_cobounded_on_closure hcClosure hproper
  exact ⟨enum,c,A,Pi,hc,hAc,hAd,hder,hbij,hzero,hproper,hproperClosed,hnegative,hmono,hzeroE,
    hpos,hheight,hheightpos,hgaps,hfront,hnorm,hprefix⟩

#print axioms exists_actual_original_comb_map_with_prefixes

end Cantor.InverseSpectral.Realization.Boundary
