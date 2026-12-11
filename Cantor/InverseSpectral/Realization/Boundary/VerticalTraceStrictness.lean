module

public import Cantor.InverseSpectral.Realization.Boundary.InfiniteSlitMonotonicity
public import TauCeti.Analysis.Complex.RealIdentity

/-! # Strictness of a vertical holomorphic boundary trace

A monotone boundary height cannot have a plateau: its constant real part
would make the holomorphic continuation constant on an interval, and the
canonical real-axis identity theorem would contradict interior injectivity.
This derives strictness from the actual continuation, without a boundary
injectivity or nonvanishing-derivative hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Metric
open scoped Topology

theorem vertical_trace_not_constant_interval {A : ℂ→ℂ} {a b u x y v : ℝ}
    (hA : DifferentiableOn ℂ A {z : ℂ|z.re∈Ioo a b})
    (hre : ∀t∈Ioo a b,(A (t:ℂ)).re=u)
    (hinj : InjOn A ({z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet))
    (hax : a≤x) (hyb : y≤b) (hxy : x<y)
    (hconstant : ∀t∈Ioo x y,(A (t:ℂ)).im=v) : False := by
  let p : ℝ := (x+y)/2
  have hpx : x<p := by dsimp [p]; linarith
  have hpy : p<y := by dsimp [p]; linarith
  have hpa : a<p := hax.trans_lt hpx
  have hpb : p<b := hpy.trans_le hyb
  have hpo : (p:ℂ)∈{z : ℂ|z.re∈Ioo a b} := by
    simpa only [mem_setOf_eq,Complex.ofReal_re] using! (show p∈Ioo a b from ⟨hpa,hpb⟩)
  have hconn : IsPreconnected {z : ℂ|z.re∈Ioo a b} :=
    ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected
  have heq : EqOn A (fun _ => (u:ℂ)+(v:ℂ)*I) {z : ℂ|z.re∈Ioo a b} := by
    apply hA.eqOn_of_frequently_ofReal_eq (differentiableOn_const _)
      (isOpen_Ioo.preimage Complex.continuous_re) hconn hpo
    have hev : ∀ᶠt : ℝ in 𝓝[≠] p,A (t:ℂ)=(u:ℂ)+(v:ℂ)*I := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (isOpen_Ioo.mem_nhds (show p∈Ioo x y from ⟨hpx,hpy⟩))] with t ht
      apply Complex.ext
      · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
          Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using!
          hre t ⟨hax.trans_lt ht.1,ht.2.trans_le hyb⟩
      · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
          Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using! hconstant t ht
    exact hev.frequently
  have hz1 : (p:ℂ)+I∈{z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet := by
    constructor
    · simpa only [mem_setOf_eq,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero] using! hpo
    · change 0<((p:ℂ)+I).im
      simp
  have hz2 : (p:ℂ)+2*I∈{z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet := by
    constructor
    · simpa using! (show p∈Ioo a b from ⟨hpa,hpb⟩)
    · change 0<((p:ℂ)+2*I).im
      norm_num
  have hbad := congrArg Complex.im (hinj hz1 hz2 ((heq hz1.1).trans (heq hz2.1).symm))
  norm_num at hbad

theorem strictMonoOn_vertical_trace_of_monotone {A : ℂ→ℂ} {a b u : ℝ} {S : Set ℝ}
    (hA : DifferentiableOn ℂ A {z : ℂ|z.re∈Ioo a b})
    (hre : ∀t∈Ioo a b,(A (t:ℂ)).re=u)
    (hinj : InjOn A ({z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet))
    (hS : S⊆Icc a b) (hmono : MonotoneOn (fun t : ℝ => (A (t:ℂ)).im) S)
    (hconv : OrdConnected S) : StrictMonoOn (fun t : ℝ => (A (t:ℂ)).im) S := by
  intro x hx y hy hxy
  have hle := hmono hx hy hxy.le
  apply lt_of_le_of_ne hle
  intro heq
  apply vertical_trace_not_constant_interval hA hre hinj (hS hx).1 (hS hy).2 hxy
    (v:=(A (x:ℂ)).im)
  intro t ht
  have htS : t∈S := hconv.out hx hy ⟨ht.1.le,ht.2.le⟩
  exact le_antisymm ((hmono htS hy ht.2.le).trans heq.symm.le) (hmono hx htS ht.1.le)

theorem strictAntiOn_vertical_trace_of_antitone {A : ℂ→ℂ} {a b u : ℝ} {S : Set ℝ}
    (hA : DifferentiableOn ℂ A {z : ℂ|z.re∈Ioo a b})
    (hre : ∀t∈Ioo a b,(A (t:ℂ)).re=u)
    (hinj : InjOn A ({z : ℂ|z.re∈Ioo a b}∩upperHalfPlaneSet))
    (hS : S⊆Icc a b) (hmono : AntitoneOn (fun t : ℝ => (A (t:ℂ)).im) S)
    (hconv : OrdConnected S) : StrictAntiOn (fun t : ℝ => (A (t:ℂ)).im) S := by
  intro x hx y hy hxy
  have hle := hmono hx hy hxy.le
  apply lt_of_le_of_ne hle
  intro heq
  apply vertical_trace_not_constant_interval hA hre hinj (hS hx).1 (hS hy).2 hxy
    (v:=(A (x:ℂ)).im)
  intro t ht
  have htS : t∈S := hconv.out hx hy ⟨ht.1.le,ht.2.le⟩
  exact le_antisymm (hmono hx htS ht.1.le) (heq.symm.le.trans (hmono htS hy ht.2.le))

#print axioms vertical_trace_not_constant_interval
#print axioms strictMonoOn_vertical_trace_of_monotone
#print axioms strictAntiOn_vertical_trace_of_antitone

end Cantor.InverseSpectral.Realization.Boundary
