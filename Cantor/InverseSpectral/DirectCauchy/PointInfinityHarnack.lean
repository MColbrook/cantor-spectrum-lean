module

public import Cantor.InverseSpectral.DirectCauchy.ExteriorInfinityHarnack
public import TauCeti.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Complex.Convex

/-! # Actual point-to-infinity Harnack comparison on a compact real carrier

The complement of a nonnegative real carrier contains the connected
reflected slit plane and is contained in its closure, so is genuinely
preconnected. Ordinary Harnack compares any actual interior point to
the fixed exterior anchor. The proved removable-infinity comparison
then gives constants independent of the chosen harmonic boundary datum.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem isPreconnected_compl_nonnegative_realCarrier {K : Set ℝ}
    (hK0 : K⊆Ici 0) : IsPreconnected (realCarrier K)ᶜ := by
  let U : Set ℂ := {z : ℂ|-z∈Complex.slitPlane}
  have hpreSlit : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
  have himage : Neg.neg '' Complex.slitPlane=U := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [U,mem_setOf_eq,neg_neg] using! hw
    · intro hz
      exact ⟨-z,hz,neg_neg z⟩
  have hpre : IsPreconnected U := himage ▸ hpreSlit.image _ continuous_neg.continuousOn
  have hdense : Dense U := Complex.dense_setOf_im_ne_zero.mono (by
    intro z hz
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [Complex.neg_im,neg_ne_zero] using! hz)
  have hsub : U⊆(realCarrier K)ᶜ := by
    intro z hz hcarrier
    rcases Complex.mem_slitPlane_iff.mp hz with hre|him
    · have hpos := hK0 hcarrier.2
      change 0≤z.re at hpos
      rw [Complex.neg_re] at hre
      linarith
    · exact him (by simp only [Complex.neg_im,hcarrier.1,neg_zero])
  exact hpre.subset_closure hsub (by rw [hdense.closure_eq];exact subset_univ _)

theorem exists_point_anchor_harnack {K : Set ℝ} (hK : IsClosed K) (hK0 : K⊆Ici 0)
    {p : ℂ} (hp : p∈(realCarrier K)ᶜ) :
    ∃C : ℝ,1≤C ∧ ∀H : ℂ→ℝ,HarmonicOnNhd H (realCarrier K)ᶜ → (∀z,0≤H z) →
      H p≤C*H (-2) ∧ H (-2)≤C*H p := by
  have hanchor : (-2:ℂ)∈(realCarrier K)ᶜ := by
    intro hz
    have h := hK0 hz.2
    norm_num at h
  have hpair : IsCompact (insert p {(-2:ℂ)}) := isCompact_singleton.insert p
  have hsub : insert p {(-2:ℂ)}⊆(realCarrier K)ᶜ := by
    intro z hz
    rcases hz with rfl|hz
    · exact hp
    · simpa only [mem_singleton_iff.mp hz] using! hanchor
  obtain ⟨C0,hC0,hbound⟩ := hpair.harnack_inequality
    (isClosed_realCarrier hK).isOpen_compl (isPreconnected_compl_nonnegative_realCarrier hK0) hsub
  refine ⟨C0+1,by linarith,?_⟩
  intro H hH hH0
  have hpPair : p∈insert p {(-2:ℂ)} := mem_insert _ _
  have haPair : (-2:ℂ)∈insert p {(-2:ℂ)} := mem_insert_of_mem _ (mem_singleton _)
  have hleft := hbound H hH (fun z _ => hH0 z) p hpPair (-2) haPair
  have hright := hbound H hH (fun z _ => hH0 z) (-2) haPair p hpPair
  constructor
  · exact hleft.trans (by nlinarith [hH0 (-2)])
  · exact hright.trans (by nlinarith [hH0 p])

theorem exists_point_infinity_harnack_on_unit_carrier {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc 0 1) {p : ℂ} (hp : p∈(realCarrier K)ᶜ) :
    ∃C : ℝ,1≤C ∧ ∀H : ℂ→ℝ,∀L : ℝ,HarmonicOnNhd H (realCarrier K)ᶜ →
      (∀z,0≤H z) → Tendsto H (cobounded ℂ) (𝓝 L) →
      H p≤C*L ∧ L≤C*H p := by
  obtain ⟨Cp,hCp,hpoint⟩ := exists_point_anchor_harnack hK (fun x hx => (hK01 hx).1) hp
  obtain ⟨Ce,hCe,hexterior⟩ := exists_uniform_exterior_infinity_harnack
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
  · intro H L hH hH0 hHL
    have hpa := hpoint H hH hH0
    have hai := hexterior H L (hH.mono hout) hH0 hHL
    constructor
    · exact hpa.1.trans (by simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left hai.1 hCp0)
    · have h := hai.2.trans (mul_le_mul_of_nonneg_left hpa.2 hCe0)
      convert! h using 1 <;> ring

#print axioms isPreconnected_compl_nonnegative_realCarrier
#print axioms exists_point_anchor_harnack
#print axioms exists_point_infinity_harnack_on_unit_carrier

end Cantor.InverseSpectral.DirectCauchy
