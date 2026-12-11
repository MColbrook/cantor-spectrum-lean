module

public import Cantor.InverseSpectral.Realization.CriticalPrimitiveCompactness
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! # The actual holomorphic and injective infinite critical primitive

Montel constructs a limit of the actual finite primitives. Weierstrass
derivative convergence identifies its derivative with the explicit infinite
product; equality at `I` identifies the function with the actual wedge
integral. Nonvanishing of that derivative rules out the constant Hurwitz
alternative. This proves injectivity without assuming a limiting conformal
map or a noncollapsing limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane TauCeti
open scoped BigOperators Topology

def infiniteCriticalPrimitive (a b c : ℕ→ℝ) (z : ℂ) : ℂ :=
  wedgeIntegral I z (infiniteCriticalDifferential a b c)

@[simp] theorem infiniteCriticalPrimitive_I (a b c : ℕ→ℝ) :
    infiniteCriticalPrimitive a b c I=0 := by
  simp [infiniteCriticalPrimitive,Complex.wedgeIntegral]

variable (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (a b c : ℕ→ℝ)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
  (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
  (s : ℕ→ℕ) (hsmono : StrictMono s)
  (hlim : ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j)))

include ha hb hs hc hsmono hlim

theorem hasDerivAt_infiniteCriticalPrimitive {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (infiniteCriticalPrimitive a b c) (infiniteCriticalDifferential a b c z) z :=
  (differentiableOn_infiniteCriticalDifferential D labels a b c ha hb hs hc s hsmono hlim).hasDerivAt_wedgeIntegral_upperHalfPlane
    ⟨I,by simp⟩ hz

theorem exists_injective_infiniteCriticalPrimitive_limit :
    InjOn (infiniteCriticalPrimitive a b c) upperHalfPlaneSet ∧
      ∃t : ℕ→ℕ, StrictMono t ∧
        TendstoLocallyUniformlyOn (fun n => (D (s (t n))).quasimomentumPrimitive)
          (infiniteCriticalPrimitive a b c) atTop upperHalfPlaneSet := by
  have hbudget n := finite_gap_prefix_budget D labels a b ha hb
    (fun j => (hc j).1.trans (hc j).2) hs (s n)
  obtain ⟨t,F,ht,hF,hconv,hFI⟩ :=
    exists_quasimomentumPrimitive_limit (fun n => D (s n)) hbudget
  have hpoly := tendstoLocallyUniformlyOn_criticalDifferential D labels a b c ha hb hs hc s hsmono hlim
  have hfinite : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (D (s (t n))).quasimomentumPrimitive upperHalfPlaneSet :=
    Eventually.of_forall (fun n => (D (s (t n))).differentiableOn_quasimomentumPrimitive)
  have hder (z : ℂ) (hz : z∈upperHalfPlaneSet) :
      deriv F z=infiniteCriticalDifferential a b c z := by
    have hdf := (hconv.deriv hfinite isOpen_upperHalfPlaneSet).tendsto_at hz
    have hdp := (hpoly.tendsto_at hz).comp ht.tendsto_atTop
    apply tendsto_nhds_unique _ hdp
    exact hdf.congr' (Eventually.of_forall (fun n =>
      (D (s (t n))).hasDerivAt_quasimomentumPrimitive hz |>.deriv))
  have hp : DifferentiableOn ℂ (infiniteCriticalPrimitive a b c) upperHalfPlaneSet :=
    fun _ hz => (hasDerivAt_infiniteCriticalPrimitive D labels a b c ha hb hs hc s hsmono hlim hz).differentiableAt.differentiableWithinAt
  have hi : I∈upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have heq : EqOn F (infiniteCriticalPrimitive a b c) upperHalfPlaneSet :=
    isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq (convex_halfSpace_im_gt 0).isPreconnected hF hp
      (fun z hz => (hder z hz).trans
        (hasDerivAt_infiniteCriticalPrimitive D labels a b c ha hb hs hc s hsmono hlim hz).deriv.symm)
      hi (by simpa only [infiniteCriticalPrimitive_I] using hFI)
  have hnonconstant : ¬∃v, ∀z∈upperHalfPlaneSet, F z=v := by
    rintro ⟨v,hv⟩
    have hlocal : F=ᶠ[𝓝 I] (fun _ => v) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hi] with z hz
      exact hv z hz
    have hzero : deriv F I=0 := by simpa using hlocal.deriv_eq
    exact infiniteCriticalDifferential_ne_zero a b c I ((hder I hi).symm.trans hzero)
  have hinj : InjOn F upperHalfPlaneSet :=
    (hurwitz_injOn isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected
      hfinite hconv (Filter.Eventually.frequently (Eventually.of_forall
        (fun n => (D (s (t n))).quasimomentumPrimitive_injOn)))).resolve_right hnonconstant
  refine ⟨?_,t,ht,hconv.congr_right heq⟩
  intro z hz w hw hzw
  exact hinj hz hw ((heq hz).trans (hzw.trans (heq hw).symm))

#print axioms infiniteCriticalPrimitive_I
#print axioms hasDerivAt_infiniteCriticalPrimitive
#print axioms exists_injective_infiniteCriticalPrimitive_limit

end Cantor.InverseSpectral.Realization
