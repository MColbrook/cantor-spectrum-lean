module

public import Cantor.InverseSpectral.Comb.VaryingFinite.MovingOmittedValues

/-! # A genuine nonconstant varying-comb limit avoids every limiting slit

All exterior quadrant points are fixed omitted values; every point of
each limiting slit is the limit of actual omitted points of the moving
slit. Genuine Hurwitz therefore puts the whole nonconstant limit image
inside the limiting open comb.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric TauCeti UpperHalfPlane
open scoped Topology

theorem mapsTo_limit_finiteComb {N : ℕ}
    (D : ℕ → Comb.Data (Fin N)) (Q : Comb.Data (Fin N))
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hmap : ∀ n, MapsTo (f n) upperHalfPlaneSet (D n).domain)
    (hposition : ∀ j, Tendsto (fun n => (D n).position j) atTop (𝓝 (Q.position j)))
    (hheight : ∀ j, Tendsto (fun n => (D n).height j) atTop (𝓝 (Q.height j)))
    (hpositive : ∀ j, 0 < Q.height j)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, F z = v) :
    MapsTo F upperHalfPlaneSet Q.domain := by
  intro z hz
  have hr : 0 < (F z).re := by
    by_contra hn
    have hnonpos := le_of_not_gt hn
    have homit : ∀ n, ∀ w ∈ upperHalfPlaneSet, f n w ≠ F z := by
      intro n w hw heq
      have h := (hmap n hw).1
      rw [heq] at h
      exact h.not_ge hnonpos
    exact avoids_limit_of_moving_omitted_values hfd hf tendsto_const_nhds homit
      (hnc (F z)) z hz rfl
  have hi : 0 < (F z).im := by
    by_contra hn
    have hnonpos := le_of_not_gt hn
    have homit : ∀ n, ∀ w ∈ upperHalfPlaneSet, f n w ≠ F z := by
      intro n w hw heq
      have h := (hmap n hw).2.1
      rw [heq] at h
      exact h.not_ge hnonpos
    exact avoids_limit_of_moving_omitted_values hfd hf tendsto_const_nhds homit
      (hnc (F z)) z hz rfl
  refine ⟨hr,hi,fun j hj => ?_⟩
  by_contra hn
  have ht : (F z).im ≤ Q.height j := le_of_not_gt hn
  let ratio : ℝ := (F z).im/Q.height j
  have hratio : 0 ≤ ratio ∧ ratio ≤ 1 :=
    ⟨div_nonneg hi.le (hpositive j).le,(div_le_one (hpositive j)).mpr ht⟩
  let omitted : ℕ → ℂ := fun n => ((D n).position j:ℂ)+
    (((D n).height j*ratio:ℝ):ℂ)*I
  have homit : ∀ n, ∀ w ∈ upperHalfPlaneSet, f n w ≠ omitted n := by
    intro n w hw heq
    have h := (hmap n hw).2.2 j (by
      rw [heq]
      simp [omitted])
    have him : (omitted n).im = (D n).height j*ratio := by simp [omitted]
    rw [heq,him] at h
    have hm := mul_le_mul_of_nonneg_left hratio.2 ((D n).height_nonneg j)
    simp only [mul_one] at hm
    exact h.not_ge hm
  have hlim : Tendsto omitted atTop (𝓝 (F z)) := by
    have h := ((Complex.continuous_ofReal.tendsto _).comp (hposition j)).add
      (((Complex.continuous_ofReal.tendsto _).comp ((hheight j).mul_const ratio)).mul_const I)
    have heq : ((Q.position j:ℂ)+((Q.height j*ratio:ℝ):ℂ)*I) = F z := by
      apply Complex.ext
      · simpa using hj.symm
      · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
        dsimp only [ratio]
        field_simp [(hpositive j).ne']
    exact heq ▸ h
  exact avoids_limit_of_moving_omitted_values hfd hf hlim homit (hnc (F z)) z hz rfl

#print axioms mapsTo_limit_finiteComb

end Cantor.InverseSpectral.Comb
