module

public import Cantor.ThinSpectrum.SharpBandCount.SharpCount

/-! # Exact band counting with ordinary endpoint-pair statements

This changes only the presentation of bands from a proof-bearing structure
to a set of endpoint pairs, suitable for the independently reviewed Challenge.
The actual Hill fundamental solutions still define the discriminant.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open Set IDS
open scoped BoundedContinuousFunction

def bandPairsMeeting (f : ℝ→ℝ) (R : ℝ) : Set (ℝ×ℝ) :=
  {p | p.1<p.2 ∧ |f p.1|=2 ∧ |f p.2|=2 ∧
    (∀ x∈Ioo p.1 p.2, |f x|<2) ∧ ∃ x∈Icc p.1 p.2, x∈Icc (-R) R}

def bandPair {f : ℝ→ℝ} (b : FloquetBand f) : ℝ×ℝ := (b.left,b.right)

theorem bandPair_injective {f : ℝ→ℝ} : Function.Injective (bandPair (f:=f)) := by
  intro b c heq
  exact FloquetBand.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

theorem bandPairsMeeting_eq_image (f : ℝ→ℝ) (R : ℝ) :
    bandPairsMeeting f R=bandPair '' {b : FloquetBand f | b.MeetsWindow R} := by
  ext p
  constructor
  · rintro ⟨hl,heL,heR,hint,hmeet⟩
    exact ⟨⟨p.1,p.2,hl,heL,heR,hint⟩,hmeet,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b.left_lt_right,b.left_edge,b.right_edge,b.elliptic,hb⟩

theorem periodic_band_pair_count (V : ℝ→ᵇℝ) {T R : ℝ} (hT : 0<T)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0≤R) :
    (bandPairsMeeting (discriminant V T) R).Finite ∧
      ((bandPairsMeeting (discriminant V T) R).ncard:ℝ)≤
        1+(T/Real.pi)*Real.sqrt (R+‖V‖) := by
  obtain ⟨hfin,hcount⟩ := periodic_band_count V hT hper hR
  rw [bandPairsMeeting_eq_image]
  exact ⟨hfin.image bandPair,by rwa [Set.ncard_image_of_injective _ bandPair_injective]⟩

#print axioms bandPair_injective
#print axioms bandPairsMeeting_eq_image
#print axioms periodic_band_pair_count

end Cantor.ThinSpectrum.SharpBandCount
