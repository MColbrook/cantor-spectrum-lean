module

public import Cantor.InverseSpectral.Realization.Boundary.CorrectedPrefixBudget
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

theorem exists_actual_original_comb_with_budgeted_truncations {E : Set ℝ}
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
        (∀j,Tendsto (fun n => extendedSlitHeight enum D labels (s n) j) atTop (𝓝 (Pi.height j))) ∧
        ∀N,∃K : FiniteGapData N,
          (∀j,K.finiteSlitBase j=Pi.position ((labels N).symm j).val) ∧
          (∀j,K.finiteSlitHeight j=Pi.height ((labels N).symm j).val) ∧
          BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet (relabeledCombPrefix Pi labels N).domain ∧
          (∑j : Fin N,(K.right j-K.left j))≤∑'g : ComplementaryGap E,g.width := by
  obtain ⟨enum,c,A,Pi,hc,hAc,hAd,hder,hbij,hzero,hproper,hproperClosed,hnegative,hmono,hzeroE,
    hpos,hheight,hheightpos,hgaps,hfront,hnorm,D,labels,s,Theta,ha,hb,hs,hbudget,hconv,hAeq,
    hroot,hbaselim,hheightlim⟩ := exists_actual_original_comb_map_with_prefixes hE hmin hU hkappa hden hgap
  exact ⟨enum,c,A,Pi,hc,hAc,hAd,hder,hbij,hzero,hproper,hproperClosed,hnegative,hmono,hzeroE,
    hpos,hheight,hheightpos,hgaps,hfront,hnorm,D,labels,s,Theta,ha,hb,hs,hbudget,hconv,hAeq,
    hroot,hbaselim,hheightlim,exists_budgeted_corrected_prefix_of_actual_limits enum D labels ha hbudget hs Pi
      hbaselim hheightlim hheightpos⟩

#print axioms exists_actual_original_comb_with_budgeted_truncations

end Cantor.InverseSpectral.Realization.Boundary