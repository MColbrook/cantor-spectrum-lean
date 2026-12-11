module

public import Cantor.InverseSpectral.DirectCauchy.PointInfinityHarnack

/-! # Infinity Harnack comparison uniform on actual compact interior sets

Ordinary Harnack on the compact set together with the fixed exterior
anchor gives one constant for every point in that set. The proved
removable-infinity comparison then compares all those actual values
with the actual harmonic limit at infinity. No boundary-measure
regularity or density assumption enters this comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem exists_compact_infinity_harnack_on_unit_carrier {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc 0 1) {S : Set ℂ}
    (hS : IsCompact S) (hSK : S⊆(realCarrier K)ᶜ) :
    ∃C : ℝ,1≤C ∧ ∀H : ℂ→ℝ,∀L : ℝ,HarmonicOnNhd H (realCarrier K)ᶜ →
      (∀z,0≤H z) → Tendsto H (cobounded ℂ) (𝓝 L) →
      ∀p∈S,H p≤C*L ∧ L≤C*H p := by
  have hK0 : K⊆Ici 0 := fun x hx => (hK01 hx).1
  have hanchor : (-2:ℂ)∈(realCarrier K)ᶜ := by
    intro hz
    have h := hK0 hz.2
    norm_num at h
  have hpair : IsCompact (insert (-2:ℂ) S) := hS.insert _
  have hsub : insert (-2:ℂ) S⊆(realCarrier K)ᶜ := by
    intro z hz
    rcases hz with rfl|hz
    · exact hanchor
    · exact hSK hz
  obtain ⟨C0,hC0,hbound⟩ := hpair.harnack_inequality
    (isClosed_realCarrier hK).isOpen_compl (isPreconnected_compl_nonnegative_realCarrier hK0) hsub
  obtain ⟨Ce,hCe,hexterior⟩ := exists_uniform_exterior_infinity_harnack
  let Cp : ℝ := C0+1
  have hCp : 1≤Cp := by dsimp only [Cp];linarith
  have hCp0 : 0≤Cp := zero_le_one.trans hCp
  have hCe0 : 0≤Ce := zero_le_one.trans hCe
  have hout : (closedBall (0:ℂ) 1)ᶜ⊆(realCarrier K)ᶜ := by
    intro z hz hcarrier
    apply hz
    have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hcarrier.1])
    rw [mem_closedBall_zero_iff,hzr,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hK01 hcarrier.2).1]
    exact (hK01 hcarrier.2).2
  refine ⟨Cp*Ce,?_,?_⟩
  · simpa only [one_mul] using! mul_le_mul hCp hCe zero_le_one hCp0
  · intro H L hH hH0 hHL p hp
    have hpPair : p∈insert (-2:ℂ) S := mem_insert_of_mem _ hp
    have haPair : (-2:ℂ)∈insert (-2:ℂ) S := mem_insert _ _
    have hleft := hbound H hH (fun z _ => hH0 z) p hpPair (-2) haPair
    have hright := hbound H hH (fun z _ => hH0 z) (-2) haPair p hpPair
    have hpa : H p≤Cp*H (-2) ∧ H (-2)≤Cp*H p := by
      constructor
      · exact hleft.trans (by dsimp only [Cp];nlinarith [hH0 (-2)])
      · exact hright.trans (by dsimp only [Cp];nlinarith [hH0 p])
    have hai := hexterior H L (hH.mono hout) hH0 hHL
    constructor
    · exact hpa.1.trans (by simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left hai.1 hCp0)
    · have h := hai.2.trans (mul_le_mul_of_nonneg_left hpa.2 hCe0)
      convert! h using 1 <;> ring

#print axioms exists_compact_infinity_harnack_on_unit_carrier

end Cantor.InverseSpectral.DirectCauchy
