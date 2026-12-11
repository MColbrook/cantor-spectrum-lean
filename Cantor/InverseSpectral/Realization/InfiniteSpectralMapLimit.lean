module

public import Cantor.InverseSpectral.Realization.InfinitePickLimit
public import Cantor.InverseSpectral.Realization.SpectralPrincipalRoot
public import Cantor.InverseSpectral.Realization.CriticalPrimitiveLimit

/-! # Constructed spectral-map limit with exact normalization at infinity

The actual finite Pick lifts construct the limiting lift. Pullback by the
actual principal square root gives the locally uniform limit of the actual
zero-normalized finite spectral maps. Its derivative is the explicit
infinite critical product. Hurwitz proves injectivity and strict quadrant
membership; no limiting conformal-map field is assumed.

The lift's imaginary-axis coefficient is exactly one, with a uniform
physical gap-budget error. Boundary continuity at spectral zero and the
complete infinite comb boundary image remain subsequent obligations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane TauCeti
open scoped BigOperators Topology

theorem exists_actual_infiniteSpectralMap_limit
    (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n) (a b c : ℕ→ℝ)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
    (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
    (s : ℕ→ℕ) (hsmono : StrictMono s)
    (hlim : ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j))) :
    ∃t : ℕ→ℕ, ∃F : ℂ→ℂ, StrictMono t ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s (t n))).finitePickLift) F atTop upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s (t n))).finiteQuasimomentum)
        (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, HasDerivAt (F ∘ spectralPrincipalRoot)
        (infiniteCriticalDifferential a b c z) z) ∧
      InjOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet, 0<(F (spectralPrincipalRoot z)).re ∧ 0<(F (spectralPrincipalRoot z)).im) ∧
      (∀w∈upperHalfPlaneSet, ‖F w-w‖≤(∑'j, (b j-a j))/(2*w.im)) ∧
      (∀y : ℝ, 0<y → (F ((y:ℂ)*I)).re=0) ∧
      Tendsto (fun y : ℝ => F ((y:ℂ)*I)/((y:ℂ)*I)) atTop (𝓝 1) := by
  have hbudget n := finite_gap_prefix_budget D labels a b ha hb
    (fun j => (hc j).1.trans (hc j).2) hs (s n)
  obtain ⟨t,F,ht,hF,hconv,hIm,hbound,haxis⟩ :=
    exists_actual_infinitePickLift_limit (fun n => D (s n)) hbudget
  have hθd : DifferentiableOn ℂ (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    hF.comp differentiableOn_spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
  have hθconv : TendstoLocallyUniformlyOn (fun n => (D (s (t n))).finiteQuasimomentum)
      (F ∘ spectralPrincipalRoot) atTop upperHalfPlaneSet :=
    (hconv.comp spectralPrincipalRoot (fun z hz => (spectralPrincipalRoot_re_im_pos hz).2)
      differentiableOn_spectralPrincipalRoot.continuousOn).congr
        (fun n z hz => finitePickLift_spectralPrincipalRoot (D (s (t n))) hz)
  have hfinite : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (D (s (t n))).finiteQuasimomentum upperHalfPlaneSet :=
    Eventually.of_forall (fun n z hz =>
      ((D (s (t n))).hasDerivAt_finiteQuasimomentum hz).differentiableAt.differentiableWithinAt)
  have hpoly := tendstoLocallyUniformlyOn_criticalDifferential D labels a b c ha hb hs hc s hsmono hlim
  have hder (z : ℂ) (hz : z∈upperHalfPlaneSet) :
      deriv (F ∘ spectralPrincipalRoot) z=infiniteCriticalDifferential a b c z := by
    have hdf := (hθconv.deriv hfinite isOpen_upperHalfPlaneSet).tendsto_at hz
    have hdp := (hpoly.tendsto_at hz).comp ht.tendsto_atTop
    apply tendsto_nhds_unique _ hdp
    exact hdf.congr' (Eventually.of_forall (fun n =>
      ((D (s (t n))).hasDerivAt_finiteQuasimomentum hz).deriv))
  have hnc (v : ℂ) : ¬∀z∈upperHalfPlaneSet, (F ∘ spectralPrincipalRoot) z=v := by
    intro hv
    have hi : I∈upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    have hlocal : (F ∘ spectralPrincipalRoot)=ᶠ[𝓝 I] (fun _ => v) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hi] with z hz
      exact hv z hz
    have hzero : deriv (F ∘ spectralPrincipalRoot) I=0 := by simpa using hlocal.deriv_eq
    exact infiniteCriticalDifferential_ne_zero a b c I ((hder I hi).symm.trans hzero)
  have hinj : InjOn (F ∘ spectralPrincipalRoot) upperHalfPlaneSet :=
    (hurwitz_injOn isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
      hfinite hθconv (Filter.Eventually.frequently (Eventually.of_forall
        (fun n => (D (s (t n))).finiteQuasimomentum_injOn)))).resolve_right (by
          rintro ⟨v,hv⟩; exact hnc v hv)
  refine ⟨t,F,ht,hF,hconv,hθconv,?_,hinj,?_,hbound,haxis,
    tendsto_infinitePickLift_div_imaginary hbound⟩
  · intro z hz
    rw [← hder z hz]
    exact (hθd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
  · intro z hz
    have hre : 0≤(F (spectralPrincipalRoot z)).re :=
      ge_of_tendsto (hθconv.tendsto_at hz).re (Eventually.of_forall (fun n =>
        ((D (s (t n))).finiteQuasimomentum_bijOn.mapsTo hz).1.le))
    have hstrict : 0<(F (spectralPrincipalRoot z)).re := by
      by_contra hneg
      have heq : (F (spectralPrincipalRoot z)).re=0 := le_antisymm (le_of_not_gt hneg) hre
      have havoid : ∃ᶠ n : ℕ in atTop, ∀w∈upperHalfPlaneSet,
          (D (s (t n))).finiteQuasimomentum w≠F (spectralPrincipalRoot z) :=
        Filter.Eventually.frequently (Eventually.of_forall (fun n w hw hvalue => by
          have hpos := ((D (s (t n))).finiteQuasimomentum_bijOn.mapsTo hw).1
          rw [hvalue,heq] at hpos
          exact lt_irrefl _ hpos))
      exact hurwitz_forall_ne isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
        hfinite hθconv havoid (hnc _) z hz rfl
    exact ⟨hstrict,(spectralPrincipalRoot_re_im_pos hz).2.trans_le
      (hIm _ (spectralPrincipalRoot_re_im_pos hz).2)⟩

#print axioms exists_actual_infiniteSpectralMap_limit

end Cantor.InverseSpectral.Realization
