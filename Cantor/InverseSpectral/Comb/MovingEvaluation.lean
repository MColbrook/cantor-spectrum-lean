module

public import Cantor.InverseSpectral.Comb.NormalLimit

/-! # Evaluating a locally uniform limit at converging arguments -/

@[expose] public section

namespace Cantor.InverseSpectral.Comb

open Set Filter
open scoped Topology

theorem tendsto_moving_evaluation {Ω : Set ℂ} {F : ℕ→ℂ→ℂ} {g : ℂ→ℂ}
    (hΩ : IsOpen Ω) (hF : TendstoLocallyUniformlyOn F g atTop Ω)
    {x : ℂ} (hx : x∈Ω) (hg : ContinuousAt g x) {u : ℕ→ℂ}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (g x)) := by
  have hclose := (hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hF x hx).comp
    (tendsto_id.prodMk hu)
  exact (hg.tendsto.comp hu).congr_uniformity hclose

#print axioms tendsto_moving_evaluation

end Cantor.InverseSpectral.Comb
