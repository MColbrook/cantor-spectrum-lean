module

public import Cantor.InverseSpectral.Realization.FiniteCombMapping
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Actual horizontal and real-boundary order of spectral-map limits

The actual finite critical differential has positive real part, so the
finite spectral map is strictly increasing in real part along every
horizontal line in the upper half-plane. Pointwise limits preserve the
order. Any subsequently constructed actual boundary limits inherit this
same monotonicity, without a boundary order assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane
open scoped Topology

theorem strictMono_finiteQuasimomentum_re_horizontal {N : ℕ} (D : FiniteGapData N)
    {y : ℝ} (hy : 0<y) :
    StrictMono (fun x : ℝ => (D.finiteQuasimomentum ((x:ℂ)+(y:ℂ)*I)).re) := by
  apply strictMono_of_deriv_pos
  intro x
  have hz : 0<((x:ℂ)+(y:ℂ)*I).im := by simpa using hy
  have htrans := (D.hasDerivAt_finiteQuasimomentum hz).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).add_const ((y:ℂ)*I))
  have hreal := htrans.real_of_complex
  simp only [mul_one,Function.comp_def,id_eq] at hreal
  rw [hreal.deriv]
  exact D.criticalDifferential_re_pos hz

#print axioms strictMono_finiteQuasimomentum_re_horizontal

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane
open scoped Topology

theorem monotone_spectral_limit_re_horizontal {k : ℕ→ℕ}
    (D : ∀n,FiniteGapData (k n)) {Theta : ℂ→ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
    {y : ℝ} (hy : 0<y) :
    Monotone (fun x : ℝ => (Theta ((x:ℂ)+(y:ℂ)*I)).re) := by
  intro a b hab
  have ha : 0<((a:ℂ)+(y:ℂ)*I).im := by simpa using hy
  have hb : 0<((b:ℂ)+(y:ℂ)*I).im := by simpa using hy
  have hle := le_of_tendsto_of_tendsto (hconv.tendsto_at ha).re (hconv.tendsto_at hb).re
    (Eventually.of_forall (fun n => ((D n).strictMono_finiteQuasimomentum_re_horizontal hy).monotone hab))
  simpa only [RCLike.re_eq_complex_re] using! hle

theorem monotone_spectral_real_boundary {Theta : ℂ→ℂ} {B : ℝ→ℂ}
    (hmono : ∀y : ℝ,0<y → Monotone (fun x : ℝ => (Theta ((x:ℂ)+(y:ℂ)*I)).re))
    (hB : ∀x : ℝ,Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x))) :
    Monotone (fun x : ℝ => (B x).re) := by
  have hpath (x : ℝ) : Tendsto (fun t : ℝ => (x:ℂ)+(t:ℂ)*I)
      (𝓝[>] 0) (𝓝[upperHalfPlaneSet] (x:ℂ)) := by
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul,add_zero] using (ht.mul_const I).const_add (x:ℂ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0<((x:ℂ)+(t:ℂ)*I).im
      simpa using ht
  intro a b hab
  have hleft := ((hB a).comp (hpath a)).re
  have hright := ((hB b).comp (hpath b)).re
  have hle := le_of_tendsto_of_tendsto hleft hright (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hmono t ht hab)
  simpa only [RCLike.re_eq_complex_re] using! hle

#print axioms monotone_spectral_limit_re_horizontal
#print axioms monotone_spectral_real_boundary

end Cantor.InverseSpectral.Realization.Boundary
