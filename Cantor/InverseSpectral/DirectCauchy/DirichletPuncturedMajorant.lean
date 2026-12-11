module

public import Cantor.InverseSpectral.DirectCauchy.DirichletSubharmonicMajorant
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicDensity

/-! # Actual Dirichlet comparison with the compactification point omitted

The original infinity harmonic measure has no atom at zero by the proved
absolute continuity theorem. A bounded subharmonic function therefore
needs its full carrier trace only away from zero. No continuity or
boundary limit is imposed at the compactification point and no condition
is imposed at planar infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_bounded_subharmonic_le_dirichlet_away_zero {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {f : C(compactSpectrum E,ℝ)} (W : BoundedDirichletInfinityWitness (compactSpectrum E) f)
    {u : ℂ→ℝ} (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    {M : ℝ} (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (htrace : ∀(x : ℝ)(hx : x∈compactSpectrum E),x≠0 →
      Tendsto u (𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ)) (𝓝 (f ⟨x,hx⟩))) :
    ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤W.extension z := by
  obtain ⟨N,hN⟩ := W.bounded
  have ho : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  have hsub : SubharmonicOn (fun z => u z-W.extension z) (realCarrier (compactSpectrum E))ᶜ :=
    hu.sub_harmonicOnNhd W.harmonic ho
  have hbound : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z-W.extension z≤M+N := by
    intro z hz
    have hn := (abs_le.mp (hN z)).1
    have hm := hub z hz
    linarith
  have hac := (actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu).1
  have hnull : (nu.map Subtype.val) ({0}:Set ℝ)=0 := hac (by simp)
  have hgood : ∀x∈compactSpectrum E,x∉({0}:Set ℝ) → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ),u z-W.extension z≤e := by
    intro x hx hxN e he
    have hx0 : x≠0 := by simpa only [mem_singleton_iff] using hxN
    have hWtrace : W.extension (x:ℂ)=f ⟨x,hx⟩ := W.trace ⟨x,hx⟩
    have ht := (htrace x hx hx0).sub
      ((W.continuous.tendsto (x:ℂ)).mono_left
        (show 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds))
    have hlim : Tendsto (fun z => u z-W.extension z)
        (𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ)) (𝓝 0) := by
      simpa only [hWtrace,sub_self] using ht
    exact (hlim.eventually (gt_mem_nhds he)).mono (fun z hz => hz.le)
  have h := actual_original_bounded_subharmonic_ae_maximum hE hmin hU hk hden nu hnu
    hnull hsub hbound hgood
  exact fun z hz => sub_nonpos.mp (h z hz)

#print axioms actual_original_bounded_subharmonic_le_dirichlet_away_zero

end Cantor.InverseSpectral.DirectCauchy
