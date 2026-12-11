module

public import Cantor.InverseSpectral.Realization.Boundary.OriginalComb
public import Cantor.InverseSpectral.Realization.Boundary.SlitBaseLimit
public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickOrder
public import Cantor.InverseSpectral.Realization.Boundary.NegativeAxis

/-! # Original-set construction of the actual normalized closed spectral map

This reuses the construction in OriginalComb with its proved finite-limit
reflection, strip bounds and horizontal order also retained as conclusions.
Only the manuscript's original spectral-set assumptions occur. This variant reuses the actual construction while retaining the genuine finite-prefix/subsequence witnesses and both proved slit-coordinate limits. The proof
constructs the enumeration, genuine finite spectral family, critical roots,
normal limit, full complex boundary extension, actual positive distinct
slit bases, positive summable heights, exact closed-gap images and complete
negative-axis range. It proves the exact zero and negative square-root
normalizations. Bijectivity onto the full infinite comb remains separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators ComplexConjugate

theorem exists_actual_original_pick_geometry_with_prefixes {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) :
    ∃enum : ℕ≃ComplementaryGap E,∃c : ℕ→ℝ,∃A : ℂ→ℂ,∃Pi : Comb.Data ℕ,∃F : ℂ→ℂ,
      (∀j,c j∈Ioo (enum j).left (enum j).right) ∧
      ContinuousOn A {z : ℂ|0≤z.im} ∧ DifferentiableOn ℂ A upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet,HasDerivAt A
        (infiniteCriticalDifferential (fun j => (enum j).left) (fun j => (enum j).right) c z) z) ∧
      InjOn A upperHalfPlaneSet ∧ A 0=0 ∧ (∀x : ℝ,x≤0 → (A (x:ℂ)).re=0) ∧
      Monotone (fun x : ℝ => (A (x:ℂ)).re) ∧
      (∀z∈upperHalfPlaneSet,0<(A z).re ∧ 0<(A z).im) ∧
      (∀x∈E,(A (x:ℂ)).im=0) ∧
      (∀j,Pi.position j=(A (c j:ℂ)).re) ∧
      (∀j,Pi.height j=(A (c j:ℂ)).im) ∧ (∀j,0<Pi.height j) ∧
      (∀j,(fun x : ℝ => A (x:ℂ)) '' Icc (enum j).left (enum j).right=
        {z : ℂ|z.re=Pi.position j ∧ 0≤z.im ∧ z.im≤Pi.height j}) ∧
      (∀r : ℝ,0≤r → ∃x : ℝ,x≤0 ∧ A (x:ℂ)=(r:ℂ)*I) ∧
      Tendsto (fun y : ℝ => A ((-(y^2):ℝ):ℂ)/((y:ℂ)*I)) atTop (𝓝 1) ∧
      DifferentiableOn ℂ F upperHalfPlaneSet ∧ EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet ∧
      (∀w∈upperHalfPlaneSet,‖F w-w‖≤(∑'g : ComplementaryGap E,g.width)/(2*w.im)) ∧
      (∀w∈upperHalfPlaneSet,F (-conj w)= -conj (F w)) ∧
      (∀w∈upperHalfPlaneSet,w.im≤(F w).im ∧ (F w).im≤w.im+(1+(∑'g : ComplementaryGap E,g.width)/2)) ∧
      (∀y : ℝ,0<y → Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re)) ∧
      (∀y : ℝ,0<y → F ((y:ℂ)*I)=A (((-(y^2):ℝ):ℂ))) ∧
      ∃D : ∀n,FiniteGapData n,∃labels : ∀n,Fin n≃Fin n,∃s : ℕ→ℕ,∃Theta : ℂ→ℂ,
        (∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left) ∧
        (∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right) ∧ StrictMono s ∧
        (∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤∑'g : ComplementaryGap E,g.width) ∧
        TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet ∧
        A=spectralLimitExtension Theta ∧
        (∀j,Tendsto (fun n => extendedCriticalRoot D labels (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) ∧
        (∀j,Tendsto (fun n => extendedSlitBase D labels (s n) j) atTop (𝓝 (Pi.position j))) ∧
        (∀j,Tendsto (fun n => extendedSlitHeight enum D labels (s n) j) atTop (𝓝 (Pi.height j))) := by
  let kap : ℝ := min kappa 1
  have hk : 0<kap := lt_min hkappa (by norm_num)
  have hk1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hk hd
  have hsum : Summable (fun j => (enum j).right-(enum j).left) :=
    hgap.comp_injective enum.injective
  have hbudget n := finite_gap_prefix_budget D labels (fun j => (enum j).left)
    (fun j => (enum j).right) ha hb (fun j => (enum j).left_lt_right.le) hsum n
  have hsub n := labeled_prefix_bands_contains_original hmin enum D labels ha hb n
  obtain ⟨t,F,ht,hF,hFconv,hThetaconv,hder,hinj,hquad,hbound,haxis,hnorm⟩ :=
    exists_actual_infiniteSpectralMap_limit D labels (fun j => (enum j).left)
      (fun j => (enum j).right) c ha hb hsum hc s hs hroot
  let Theta : ℂ→ℂ := F ∘ spectralPrincipalRoot
  have hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet :=
    fun _ hz => (hder _ hz).differentiableAt.differentiableWithinAt
  have hs' : StrictMono (s ∘ t) := hs.comp ht
  have hroot' j : Tendsto (fun n => extendedCriticalRoot D labels (fun i => (enum i).left)
      ((s ∘ t) n) j) atTop (𝓝 (c j)) := (hroot j).comp ht.tendsto_atTop
  let A : ℂ→ℂ := spectralLimitExtension Theta
  let Pi : Comb.Data ℕ := actualInfiniteCombData enum D labels ha hb hbudget hE hmin hU hk hk1 hd
    hs' hTheta hThetaconv hquad hc hroot'
  have hreal := tendsto_actual_spectralLimitExtension_real enum D labels ha hb hbudget hE hmin hU hk hk1 hd
    hs' hTheta hThetaconv
  have hcont := continuousOn_actual_spectralLimitExtension enum D labels ha hb hbudget hE hmin hU hk hk1 hd
    hs' hTheta hThetaconv
  have hpull : EqOn Theta (F ∘ spectralPrincipalRoot) upperHalfPlaneSet := fun _ _ => rfl
  have horigin : Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_infinitePickLift_origin_of_actual_modulus hE (fun n => D (s (t n)))
      (fun n => hbudget (s (t n))) (fun n => hsub (s (t n))) hk hk1 _ hFconv
    simpa only [zero_sub,zero_add] using hd 0 hmin.1
  have hzero : A 0=0 := spectralLimitExtension_zero_of_pick_origin hF hpull hreal hcont horigin
  have hnegative : ∀x : ℝ,x≤0 → (A (x:ℂ)).re=0 :=
    fun _ hx => spectralLimitExtension_negative_re_zero hF hpull hreal haxis hzero hx
  have hderA (z : ℂ) (hz : z∈upperHalfPlaneSet) : HasDerivAt A
      (infiniteCriticalDifferential (fun j => (enum j).left) (fun j => (enum j).right) c z) z := by
    apply (hder z hz).congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact spectralLimitExtension_eq hTheta hw
  have hmono : Monotone (fun x : ℝ => (A (x:ℂ)).re) :=
    monotone_actual_spectralLimitExtension_real enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hTheta hThetaconv
  refine ⟨enum,c,A,Pi,F,?_,hcont,differentiableOn_spectralLimitExtension hTheta,hderA,?_,hzero,hnegative,hmono,?_,?_,?_,?_,?_,?_,?_,?_,hF,?_,?_,?_,?_,?_,?_,?_⟩
  · exact criticalLimit_mem_gap enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hc hroot'
  · intro z hz w hw heq
    apply hinj hz hw
    change Theta z=Theta w
    rw [←spectralLimitExtension_eq hTheta hz,←spectralLimitExtension_eq hTheta hw]
    exact heq
  · intro z hz
    change 0<(spectralLimitExtension Theta z).re ∧ 0<(spectralLimitExtension Theta z).im
    rw [spectralLimitExtension_eq hTheta hz]
    exact hquad z hz
  · intro x hx
    rw [actual_spectralLimitExtension_real_im enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hTheta hThetaconv]
    exact infiniteMartin_zero_on_original enum D labels ha hb hmin ⟨by simp,hx⟩
  · exact fun _ => rfl
  · intro j
    exact (actual_spectralLimitExtension_real_im enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hTheta hThetaconv (c j)).symm
  · exact infiniteMartin_criticalLimit_pos enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hroot'
  · exact actual_closed_gap_spectral_slit_image enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hTheta hThetaconv hc hroot'
  · exact fun _ hr => exists_negative_spectral_preimage_of_imaginary hF hpull hreal hcont horigin haxis hbound hr
  · apply (tendsto_infinitePickLift_div_imaginary hbound).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    exact congrArg (fun z : ℂ => z/((y:ℂ)*I)) (spectralLimitExtension_negative_value hF hpull hreal hy).symm
  · exact fun _ hz => spectralLimitExtension_eq hTheta hz
  · have hmass : (∑'j : ℕ,((enum j).right-(enum j).left))=
        ∑'g : ComplementaryGap E,g.width := enum.tsum_eq (fun g => g.width)
    simpa only [hmass] using hbound
  · exact fun _ hw => pick_limit_reflection (fun n => D (s (t n))) hFconv hw
  · intro w hw
    have hmass : (∑'j : ℕ,((enum j).right-(enum j).left))=
        ∑'g : ComplementaryGap E,g.width := enum.tsum_eq (fun g => g.width)
    simpa only [hmass] using pick_limit_im_strip (fun n => D (s (t n))) hFconv
      (fun n => hbudget (s (t n))) hw
  · exact fun _ hy => monotone_pick_limit_re_horizontal (fun n => D (s (t n))) hFconv hy
  · exact fun _ hy => (spectralLimitExtension_negative_value hF hpull hreal hy).symm

  · refine ⟨D,labels,s ∘ t,Theta,ha,hb,hs',?_,hThetaconv,rfl,hroot',?_,?_⟩
    · intro n
      have hmass : (∑'j : ℕ,((enum j).right-(enum j).left))=
          ∑'g : ComplementaryGap E,g.width := enum.tsum_eq (fun g => g.width)
      simpa only [hmass] using hbudget n
    · exact tendsto_extendedSlitBase enum D labels ha hb hbudget hE hmin hU hk hk1 hd
        hs' hTheta hThetaconv
        (criticalLimit_mem_gap enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hc hroot')
    · exact tendsto_extendedSlitHeight enum D labels ha hb hbudget hE hmin hU hk hk1 hd hs' hroot'
#print axioms exists_actual_original_pick_geometry_with_prefixes

end Cantor.InverseSpectral.Realization.Boundary
