module

public import Cantor.InverseSpectral.DirectCauchy.ConeMaximal

/-! # Every actual radial value lifts to a cone with uniform harmonic loss

The closest point of the genuine closed carrier either already belongs
to the cone or supplies an actual empty interval of its distance radius.
The proved strip Harnack theorem then lifts the value to height twice
that distance. The lifting constant is uniform in the carrier and scale.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_uniform_radial_harmonic_lift :
    ∃C : ℝ,1≤C ∧ ∀(K : Set ℝ),IsClosed K → K.Nonempty → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (realCarrier K)ᶜ → (∀z∈(realCarrier K)ᶜ,0≤u z) →
      ∀x y : ℝ,0<y → ∃Y : ℝ,0<Y ∧
        (∃t∈K,|x-t|≤Y/2) ∧
        u ((x:ℂ)+(y:ℂ)*I)≤C*u ((x:ℂ)+(Y:ℂ)*I) := by
  obtain ⟨C,hC,hcomp⟩ := exists_denjoy_vertical_lift_constant
  refine ⟨C,hC,?_⟩
  intro K hK hne u hu hn x y hy
  obtain ⟨t,ht,hnearest⟩ := hK.exists_infDist_eq_dist hne x
  let d : ℝ := infDist x K
  have hd : 0≤d := infDist_nonneg
  have heq : |x-t|=d := by simpa only [Real.dist_eq,d] using hnearest.symm
  by_cases hnear : 2*d≤y
  · refine ⟨y,hy,⟨t,ht,by rw [heq];linarith⟩,?_⟩
    have hxy : (x:ℂ)+(y:ℂ)*I∈(realCarrier K)ᶜ := by
      intro hz
      have h := hz.1
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero] at h
      exact hy.ne' h
    nlinarith [hn _ hxy]
  · have hdpos : 0<d := by linarith
    have hgap : Disjoint K (Ioo (x-d) (x+d)) := by
      apply disjoint_left.mpr
      intro s hs hsin
      have hle : d≤|x-s| := by simpa only [d,Real.dist_eq] using infDist_le_dist_of_mem (x:=x) hs
      have hlt : |x-s|<d := by
        rw [abs_lt]
        constructor <;> linarith [hsin.1,hsin.2]
      exact not_lt_of_ge hle hlt
    refine ⟨2*d,by linarith,⟨t,ht,by rw [heq];linarith⟩,?_⟩
    exact hcomp K x d hdpos hgap u hu hn y ⟨hy.le,(lt_of_not_ge hnear).le⟩

#print axioms exists_uniform_radial_harmonic_lift

end Cantor.InverseSpectral.DirectCauchy
