module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletInfinity
public import Cantor.InverseSpectral.InfiniteAbel.BoundedDirichletUniqueness

/-! # Genuine uniqueness of bounded compact Denjoy extensions

The proved logarithmic barrier comparison gives uniqueness for actual
bounded harmonic functions with the same continuous carrier trace.
No boundary value at infinity is assumed. The literal compactification
has positive finite Lebesgue measure by its proved original-data density.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem bounded_compact_denjoy_extension_unique {K : Set ℝ} (hK : IsClosed K) (hb : IsBounded K)
    (hm : 0 < volume.real K) {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfH : HarmonicOnNhd f (realCarrier K)ᶜ) (hgH : HarmonicOnNhd g (realCarrier K)ᶜ)
    {M N : ℝ} (hfM : ∀ z, |f z| ≤ M) (hgN : ∀ z, |g z| ≤ N)
    (heq : EqOn f g (realCarrier K)) : f = g := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hfM 0)
  have hN : 0 ≤ N := (abs_nonneg (g 0)).trans (hgN 0)
  have hbound : ∀ z ∈ (realCarrier K)ᶜ, |(f-g) z| ≤ M+N := by
    intro z _
    have h := (norm_sub_le (f z) (g z)).trans (add_le_add (hfM z) (hgN z))
    simp only [Real.norm_eq_abs] at h
    convert! h using 1
  have hzero : ∀ ξ ∈ realCarrier K, Tendsto (f-g) (𝓝[(realCarrier K)ᶜ] ξ) (𝓝 0) := by
    intro ξ hξ
    have ht : Tendsto (f-g) (𝓝[(realCarrier K)ᶜ] ξ) (𝓝 (f ξ-g ξ)) :=
      (hf.continuousAt.tendsto.sub hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa only [heq hξ, sub_self] using ht
  have hident := bounded_harmonic_zero_of_zero_denjoy_trace hK hK.measurableSet hb hm subset_rfl
    (hfH.sub hgH) (add_nonneg hM hN) hbound hzero
  funext z
  by_cases hz : z ∈ realCarrier K
  · exact heq hz
  · have h := hident z hz
    change f z-g z = 0 at h
    exact sub_eq_zero.mp h

theorem bounded_original_compact_dirichlet_unique {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0)
    {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
    (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfH : HarmonicOnNhd f (realCarrier (compactSpectrum E))ᶜ)
    (hgH : HarmonicOnNhd g (realCarrier (compactSpectrum E))ᶜ)
    {M N : ℝ} (hfM : ∀ z, |f z| ≤ M) (hgN : ∀ z, |g z| ≤ N)
    (heq : EqOn f g (realCarrier (compactSpectrum E))) : f = g := by
  have hb : IsBounded (compactSpectrum E) := (isCompact_compactSpectrum hE hmin).isBounded
  have hm : 0 < volume.real (compactSpectrum E) :=
    ENNReal.toReal_pos (compactSpectrum_measure_pos hE hmin hk hk1 hden).ne' hb.measure_lt_top.ne
  exact bounded_compact_denjoy_extension_unique (isClosed_compactSpectrum hE hmin) hb hm
    hf hg hfH hgH hfM hgN heq

#print axioms bounded_compact_denjoy_extension_unique
#print axioms bounded_original_compact_dirichlet_unique

end Cantor.InverseSpectral.InfiniteAbel
