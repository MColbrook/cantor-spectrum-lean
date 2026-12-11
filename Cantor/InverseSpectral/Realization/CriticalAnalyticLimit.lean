module

public import Cantor.InverseSpectral.Realization.CriticalDifferentialLimit
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphy of the actual infinite critical differential

Compact-parameter estimates give genuine locally uniform convergence on
the upper half-plane. Mathlib's kernel-checked Weierstrass theorem then
proves holomorphy of the explicit infinite logarithmic product. No limit
holomorphy or nonvanishing hypothesis is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane
open scoped Topology

variable (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (a b c : ℕ→ℝ)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
  (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
  (s : ℕ→ℕ) (hsmono : StrictMono s)
  (hlim : ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j)))

include ha hb hs hc hsmono hlim

theorem tendstoLocallyUniformlyOn_criticalDifferential :
    TendstoLocallyUniformlyOn (fun n z => (D (s n)).criticalDifferential z)
      (infiniteCriticalDifferential a b c) atTop upperHalfPlaneSet := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mpr
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  · letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨z0,hz0,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    let Z : C(K,ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
    have hZ (x : K) : 0<(Z x).im := hKsub x.property
    have hu := tendstoUniformly_criticalDifferential Z hZ D labels a b c ha hb hs hc s hsmono hlim
      (hKsub hz0) (fun x => hmin x.property)
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu

theorem differentiableOn_infiniteCriticalDifferential :
    DifferentiableOn ℂ (infiniteCriticalDifferential a b c) upperHalfPlaneSet :=
  (tendstoLocallyUniformlyOn_criticalDifferential D labels a b c ha hb hs hc s hsmono hlim).differentiableOn
    (Eventually.of_forall (fun n => (D (s n)).differentiableOn_criticalDifferential))
      isOpen_upperHalfPlaneSet

theorem infiniteCriticalDifferential_re_nonneg {z : ℂ} (hz : 0<z.im) :
    0≤(infiniteCriticalDifferential a b c z).re := by
  have hconv :=
    (tendstoLocallyUniformlyOn_criticalDifferential D labels a b c ha hb hs hc s hsmono hlim).tendsto_at hz
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hconv)
    (Eventually.of_forall (fun n => ((D (s n)).criticalDifferential_re_pos hz).le))

omit ha hb hs hc hsmono hlim in
theorem infiniteCriticalDifferential_ne_zero (z : ℂ) :
    infiniteCriticalDifferential a b c z≠0 :=
  div_ne_zero (Complex.exp_ne_zero _) (by norm_num)

#print axioms tendstoLocallyUniformlyOn_criticalDifferential
#print axioms differentiableOn_infiniteCriticalDifferential
#print axioms infiniteCriticalDifferential_re_nonneg
#print axioms infiniteCriticalDifferential_ne_zero

end Cantor.InverseSpectral.Realization
