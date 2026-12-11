module

public import Cantor.InverseSpectral.InfiniteAbel.MovingFiniteCoordinateConvergence
public import Cantor.InverseSpectral.InfiniteAbel.AngularDivisors

/-! # Genuine uniform evaluation along moving physical gap nodes

The endpoint limits and the cosine node give actual joint convergence
of moving evaluation points. The proved joint characterization of local
uniform convergence then passes the moving harmonic functions through
those points. Compactness of the entire divisor circle upgrades this
to uniform convergence, including the identified gap endpoints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem tendstoUniformly_moving_gapNode_evaluation {F : ℕ → ℂ → ℝ} {omega : ℂ → ℝ}
    (hc : Continuous omega) (hF : TendstoLocallyUniformly F omega atTop)
    {a b : ℕ → ℝ} {A B : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    TendstoUniformly (fun n theta => F n (gapNode (a n) (b n) theta : ℂ))
      (fun theta => omega (gapNode A B theta : ℂ)) atTop := by
  have hlimit : Continuous (fun theta : Real.Angle => omega (gapNode A B theta : ℂ)) :=
    hc.comp (Complex.continuous_ofReal.comp (continuous_gapNode A B))
  have hlocal : TendstoLocallyUniformly (fun n theta => F n (gapNode (a n) (b n) theta : ℂ))
      (fun theta => omega (gapNode A B theta : ℂ)) atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    apply (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hlimit.continuousOn).mpr
    intro theta _
    have hfst : Tendsto (Prod.fst : (ℕ × Real.Angle) → ℕ) (atTop ×ˢ 𝓝 theta) atTop := tendsto_fst
    have hsnd : Tendsto (Prod.snd : (ℕ × Real.Angle) → Real.Angle) (atTop ×ˢ 𝓝 theta) (𝓝 theta) := tendsto_snd
    have hcos := Real.Angle.continuous_cos.continuousAt.tendsto.comp hsnd
    have hpoint : Tendsto (fun p : ℕ × Real.Angle =>
        (gapNode (a p.1) (b p.1) p.2 : ℂ)) (atTop ×ˢ 𝓝 theta) (𝓝 (gapNode A B theta : ℂ)) := by
      apply Complex.continuous_ofReal.continuousAt.tendsto.comp
      change Tendsto (fun p : ℕ × Real.Angle => a p.1+(b p.1-a p.1)*(1-p.2.cos)/2)
        (atTop ×ˢ 𝓝 theta) (𝓝 (A+(B-A)*(1-theta.cos)/2))
      exact (ha.comp hfst).add (((hb.comp hfst).sub (ha.comp hfst)).mul
        (tendsto_const_nhds.sub hcos) |>.div_const 2)
    have heval := (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hc.continuousOn).mp
      (tendstoLocallyUniformlyOn_univ.mpr hF) (gapNode A B theta : ℂ) (mem_univ _)
    exact heval.comp (hfst.prodMk hpoint)
  exact tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hlocal

#print axioms tendstoUniformly_moving_gapNode_evaluation

end Cantor.InverseSpectral.InfiniteAbel
