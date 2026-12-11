module

public import Cantor.InverseSpectral.Realization.Boundary.ConvexContinuation
public import Cantor.InverseSpectral.Realization.Boundary.CriticalHeightLimit

/-! # Actual spectral-map continuation through each original open gap

The actual all-plane Martin limit is even and harmonic on every entire
vertical gap strip. Its upper-half-plane conjugate is the actual spectral
map. Canonical harmonic conjugation therefore constructs a holomorphic
continuation to the full strip, and evenness forces all real gap values
onto one vertical line. Neither the continuation nor its slit line is a
supplied datum.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology BigOperators ComplexConjugate

theorem infiniteMartin_conj (D : ∀n,FiniteGapData n) (z : ℂ) :
    infiniteMartin D (conj z)=infiniteMartin D z := by
  have hfold : upperFold (conj z)=upperFold z := by simp [upperFold]
  simp only [infiniteMartin,FiniteGapData.finiteMartin,evenImaginaryExtension,hfold]

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)
  {G : ℝ} (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)

include ha hb hG

theorem exists_actual_spectral_gap_continuation (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
    (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
    (j : ℕ) :
    ∃A : ℂ→ℂ, AnalyticOnNhd ℂ A {z : ℂ|z.re∈(enum j).carrier} ∧
      EqOn A Theta ({z : ℂ|z.re∈(enum j).carrier}∩upperHalfPlaneSet) ∧
      EqOn (fun z => (A z).im) (infiniteMartin D) {z : ℂ|z.re∈(enum j).carrier} ∧
      ∃u : ℝ,∀x∈(enum j).carrier,(A (x:ℂ)).re=u := by
  let U : Set ℂ := {z : ℂ|z.re∈(enum j).carrier}
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : Convex ℝ U :=
    (convex_halfSpace_re_gt (enum j).left).inter (convex_halfSpace_re_lt (enum j).right)
  have hUne : (U∩upperHalfPlaneSet).Nonempty := by
    let z0 : ℂ := (((enum j).left+(enum j).right)/2:ℝ)+I
    refine ⟨z0,?_,?_⟩
    · change (enum j).left<z0.re ∧ z0.re<(enum j).right
      dsimp only [z0]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
      constructor <;> linarith [(enum j).left_lt_right]
    · change 0<z0.im
      simp [z0]
  have hsub : U⊆(realCarrier E)ᶜ := by
    intro z hz hzin
    exact (enum j).not_mem hz hzin.2
  have hM := (harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU).mono hsub
  obtain ⟨A,hA,hmatch,him⟩ := exists_analytic_continuation_on_convex_of_harmonic_imaginary
    hTheta hUo hUc hUne hM (fun z hz =>
      (infiniteMartin_eq_im_spectral_limit enum D labels ha hb hG hs hconv hz.2).symm)
  have hsym : MapsTo conj U U := by
    intro z hz
    change (conj z).re∈(enum j).carrier
    simpa only [Complex.conj_re] using! hz
  obtain ⟨u,hu⟩ := exists_vertical_boundary_line_of_even_imaginary hA hUo
    ⟨hUne.mono inter_subset_left,hUc.isPreconnected⟩ hsym him (infiniteMartin_conj D)
  exact ⟨A,hA,hmatch,him,u,fun x hx => hu x (by
    simpa only [U,Set.mem_setOf_eq,Complex.ofReal_re] using! hx)⟩

#print axioms infiniteMartin_conj
#print axioms exists_actual_spectral_gap_continuation

end Cantor.InverseSpectral.Realization.Boundary
