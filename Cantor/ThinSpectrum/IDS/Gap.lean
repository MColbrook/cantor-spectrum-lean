module

public import Cantor.ThinSpectrum.RationalPhase
public import Cantor.ThinSpectrum.BandCount.IntervalCover

/-! # Two isolated equal-sign edges bound a genuine spectral gap

If the actual discriminant is +2 at both endpoints, has no other +2 edge
inside, and stays above -2, its interior is hyperbolic. Otherwise the
actual arccos phase would be differentiable and have equal endpoint values,
so Rolle's theorem would contradict its proved nonzero derivative.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open Set Cantor.Operators
open scoped BoundedContinuousFunction

theorem discriminant_gt_two_between_equal_edges {V : ℝ → ℝ} (hV : Continuous V)
    {T a b : ℝ} (hT : 0 < T) (hper : Function.Periodic V T) (hab : a<b)
    (ha : discriminant V T a=2) (hb : discriminant V T b=2)
    (hno : ∀ E∈Ioo a b, discriminant V T E≠2)
    (hlower : ∀ E∈Ioo a b, -2 < discriminant V T E) :
    ∀ E∈Ioo a b, 2 < discriminant V T E := by
  intro E hE
  by_contra hn
  have hlt : discriminant V T E<2 := lt_of_le_of_ne (le_of_not_gt hn) (hno E hE)
  have hcont : Continuous (discriminant V T) := continuous_realFundamental_trace hV T
  have hupper := BandCount.continuous_lt_on_interval_of_no_boundary hcont hE hlt hno
  have helliptic : ∀ x∈Ioo a b, |discriminant V T x|<2 :=
    fun x hx => abs_lt.mpr ⟨hlower x hx,hupper x hx⟩
  have hdiff : DifferentiableOn ℝ (floquetPhase V T) (Ioo a b) :=
    fun x hx => (differentiableAt_floquetPhase hV T x (helliptic x hx)).differentiableWithinAt
  have heq : floquetPhase V T a=floquetPhase V T b := by simp only [floquetPhase,ha,hb]
  obtain ⟨x,hx,hderiv⟩ := exists_deriv_eq_slope (floquetPhase V T) hab
    (continuous_floquetPhase hV T).continuousOn hdiff
  rw [heq,sub_self,zero_div] at hderiv
  exact deriv_floquetPhase_ne_zero hV hT hper (helliptic x hx) hderiv

theorem same_edge_interval_disjoint_spectrum (V : ℝ →ᵇ ℝ) {T a b : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V:ℝ→ℝ) T) (hab : a<b)
    (ha : discriminant V T a=2) (hb : discriminant V T b=2)
    (hno : ∀ E∈Ioo a b, discriminant V T E≠2)
    (hlower : ∀ E∈Ioo a b, -2 < discriminant V T E) :
    Disjoint (Ioo a b) (schrodingerSpectrum V) := by
  apply Set.disjoint_left.mpr
  intro E hE hspectrum
  have hgt := discriminant_gt_two_between_equal_edges V.continuous hT hper hab ha hb hno hlower E hE
  have hband := (mem_schrodingerSpectrum_iff_abs_trace_le_two V hT hper).mp hspectrum
  change |discriminant V T E|≤2 at hband
  linarith [le_abs_self (discriminant V T E)]

#print axioms discriminant_gt_two_between_equal_edges
#print axioms same_edge_interval_disjoint_spectrum

end Cantor.ThinSpectrum.IDS
