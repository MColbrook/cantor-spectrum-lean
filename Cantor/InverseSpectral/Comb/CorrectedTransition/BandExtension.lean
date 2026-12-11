module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.RealInverseLimits
public import Cantor.InverseSpectral.Comb.LocalBoundaryOrder

/-! # Constructed continuous inverse compositions on a closed band

Interior inverse values and their actual one-sided endpoint limits
construct a continuous closed-band function. Endpoint values are fixed
by the limits, not by an arbitrary choice on a plateau fiber.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Filter Function
open scoped Topology

theorem exists_continuous_band_extension {r invf : ℝ → ℝ} {a b u v L R : ℝ}
    (hab : a < b) (hrc : ContinuousOn r (Icc a b))
    (hra : r a = u) (hrb : r b = v)
    (hrange : ∀ x ∈ Ioo a b, r x ∈ Ioo u v)
    (hic : ContinuousOn invf (Ioo u v))
    (hleft : Tendsto invf (𝓝[>] u) (𝓝 L))
    (hright : Tendsto invf (𝓝[<] v) (𝓝 R)) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Icc a b) ∧ EqOn B (invf ∘ r) (Ioo a b) ∧ B a = L ∧ B b = R := by
  have hsub : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  have hargleft : Tendsto r (𝓝[Ioo a b] a) (𝓝[>] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hra] using ((hrc a ⟨le_rfl,hab.le⟩).mono Ioo_subset_Icc_self).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hrange x hx).1
  have hargright : Tendsto r (𝓝[Ioo a b] b) (𝓝[<] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hrb] using ((hrc b ⟨hab.le,le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hrange x hx).2
  have hlimleft : Tendsto (invf ∘ r) (𝓝[Ioo a b] a) (𝓝 L) := hleft.comp hargleft
  have hlimright : Tendsto (invf ∘ r) (𝓝[Ioo a b] b) (𝓝 R) := hright.comp hargright
  have hmid (x : ℝ) (hx : x ∈ Ioo a b) : ContinuousAt (invf ∘ r) x := by
    have hrcx : ContinuousAt r x := (hrc x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hicx : ContinuousAt invf (r x) :=
      (hic (r x) (hrange x hx)).continuousAt (isOpen_Ioo.mem_nhds (hrange x hx))
    exact hicx.comp hrcx
  let B : ℝ → ℝ := extendFrom (Ioo a b) (invf ∘ r)
  have hBc : ContinuousOn B (Icc a b) := by
    apply continuousOn_extendFrom hsub
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxa | hxa
    · subst x
      exact ⟨L,hlimleft⟩
    · rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · subst x
        exact ⟨R,hlimright⟩
      · exact ⟨(invf ∘ r) x,(hmid x ⟨hxa,hxb⟩).tendsto.mono_left nhdsWithin_le_nhds⟩
  refine ⟨B,hBc,?_,?_,?_⟩
  · intro x hx
    exact extendFrom_extends (fun y hy => (hmid y hy).continuousWithinAt) x hx
  · exact extendFrom_eq (hsub ⟨le_rfl,hab.le⟩) hlimleft
  · exact extendFrom_eq (hsub ⟨hab.le,le_rfl⟩) hlimright

#print axioms exists_continuous_band_extension

end Cantor.InverseSpectral.Comb
