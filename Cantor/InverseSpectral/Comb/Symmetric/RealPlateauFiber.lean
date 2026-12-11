module

public import Cantor.InverseSpectral.Realization.Boundary.SpectralRealOrder
public import Cantor.InverseSpectral.Comb.Symmetric.MovingGapPlateau

/-! # Exact real plateau fibers follow from actual zero-height gap endpoints

If the monotone real trace had an extra point in this fiber outside the
physical gap, one of the true zero-height endpoints would lie inside a
constant-real-part interval. The proved boundary plateau theorem excludes
this for a genuine upper-half-plane map with positive imaginary part.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem real_plateau_fiber_of_zero_endpoints {A : ℂ → ℂ} {a b u : ℝ}
    (hAc : ContinuousOn A {z : ℂ|0≤z.im})
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hpos : ∀z∈upperHalfPlaneSet,0<(A z).im)
    (hmono : Monotone (fun x : ℝ => (A (x:ℂ)).re))
    (hab : a<b) (ha : A (a:ℂ)=(u:ℂ)) (hb : A (b:ℂ)=(u:ℂ)) (x : ℝ) :
    (A (x:ℂ)).re=u ↔ x∈Icc a b := by
  have hare : (A (a:ℂ)).re=u := by rw [ha];rfl
  have hbre : (A (b:ℂ)).re=u := by rw [hb];rfl
  have hflat {p q : ℝ} (hp : (A (p:ℂ)).re=u) (hq : (A (q:ℂ)).re=u) :
      ∀t∈Ioo p q,(A (t:ℂ)).re=(A (p:ℂ)).re := by
    intro t ht
    have hlo := hmono ht.1.le
    have hhi := hmono ht.2.le
    change (A (p:ℂ)).re≤(A (t:ℂ)).re at hlo
    change (A (t:ℂ)).re≤(A (q:ℂ)).re at hhi
    rw [hq,←hp] at hhi
    exact le_antisymm hhi hlo
  constructor
  · intro hx
    constructor
    · by_contra hn
      have hxa : x<a := lt_of_not_ge hn
      exact boundary_plateau_excludes_imaginary_zero hAc hAd hpos (hflat hx hbre)
        ⟨hxa,hab⟩ (by rw [ha];exact Complex.ofReal_im u)
    · by_contra hn
      have hbx : b<x := lt_of_not_ge hn
      exact boundary_plateau_excludes_imaginary_zero hAc hAd hpos (hflat hare hx)
        ⟨hab,hbx⟩ (by rw [hb];exact Complex.ofReal_im u)
  · intro hx
    have hlo := hmono hx.1
    have hhi := hmono hx.2
    change (A (a:ℂ)).re≤(A (x:ℂ)).re at hlo
    change (A (x:ℂ)).re≤(A (b:ℂ)).re at hhi
    rw [hare] at hlo
    rw [hbre] at hhi
    exact le_antisymm hhi hlo

#print axioms real_plateau_fiber_of_zero_endpoints

end Cantor.InverseSpectral.Comb
