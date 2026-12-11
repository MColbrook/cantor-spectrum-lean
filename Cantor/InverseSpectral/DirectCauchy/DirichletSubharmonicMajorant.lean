module

public import Cantor.InverseSpectral.DirectCauchy.DirichletBoundaryMass
public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.OriginalMaximum

/-! # A genuine bounded subharmonic function lies below its Dirichlet datum

The proved original-carrier maximum principle supplies the comparison on
the entire complement, including real gaps and the lower half-plane.
Only the actual function's subharmonicity, boundedness, continuity and
carrier inequality are used; no behavior at infinity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_bounded_subharmonic_le_dirichlet {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {f : C(compactSpectrum E,ℝ)} (W : BoundedDirichletInfinityWitness (compactSpectrum E) f)
    {u : ℂ→ℝ} (hc : Continuous u)
    (hu : SubharmonicOn u (realCarrier (compactSpectrum E))ᶜ)
    {M : ℝ} (hub : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z≤M)
    (htrace : ∀x : compactSpectrum E,u (x.val:ℂ)≤f x) :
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
  have hgood : ∀x∈compactSpectrum E,x∉(∅:Set ℝ) → ∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ),u z-W.extension z≤e := by
    intro x hx _ e he
    have hlim := ((hc.sub W.continuous).tendsto (x:ℂ)).mono_left
      (show 𝓝[(realCarrier (compactSpectrum E))ᶜ] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
    have hle : u (x:ℂ)-W.extension (x:ℂ)≤0 := by
      rw [W.trace ⟨x,hx⟩]
      exact sub_nonpos.mpr (htrace ⟨x,hx⟩)
    exact (hlim.eventually (gt_mem_nhds (hle.trans_lt he))).mono (fun z hz => hz.le)
  have h := actual_original_bounded_subharmonic_ae_maximum hE hmin hU hk hden nu hnu
    (N:=∅) (by simp) hsub hbound hgood
  exact fun z hz => sub_nonpos.mp (h z hz)

#print axioms actual_original_bounded_subharmonic_le_dirichlet

end Cantor.InverseSpectral.DirectCauchy
