module

public import Cantor.InverseSpectral.HomogeneousPW.LocalHarnack
public import Cantor.InverseSpectral.DirectCauchy.HomogeneousCompactification

/-! # A genuine uniform harmonic lift above an actual complementary interval

Canonical Harnack comparison on one fixed compact imaginary segment in
a strip is transported by an actual affine map. Any positive harmonic
function in a Denjoy domain can therefore be compared with its value
above the same real coordinate at height twice a known gap radius. This
is an analytic input to Zinsmeister's radial-to-boundary maximal estimate.

The affine transport follows the checked proof of
HomogeneousPW.exists_strip_harnack_constant (interval_merging agent),
with the two comparison points reversed and a fixed imaginary segment.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Set Metric TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

theorem exists_strip_vertical_lift_constant :
    ∃C : ℝ,1≤C ∧ ∀x d : ℝ,0<d → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (gapStrip x d) → (∀z∈gapStrip x d,0≤u z) →
      ∀y∈Icc (0:ℝ) (2*d),
        u ((x:ℂ)+(y:ℂ)*I)≤C*u ((x:ℂ)+((2*d:ℝ):ℂ)*I) := by
  let U : Set ℂ := {z|z.re∈Ioo (-1) 1}
  let K : Set ℂ := (fun t : ℝ => (t:ℂ)*I) '' Icc (0:ℝ) 2
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : IsPreconnected U :=
    ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKU : K⊆U := by
    rintro z ⟨t,ht,rfl⟩
    norm_num [U]
  obtain ⟨C,hC,hcomp⟩ := hK.harnack_inequality hUo hUc hKU
  refine ⟨C+1,by linarith,?_⟩
  intro x d hd u hu hn y hy
  let v : ℂ→ℝ := fun w => u ((x:ℂ)+d • w)
  have hmap (w : ℂ) (hw : w∈U) : (x:ℂ)+d • w∈gapStrip x d := by
    change |((x:ℂ)+d • w).re-x|<d
    simp only [real_smul,smul_eq_mul,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_sub_cancel_left]
    rw [abs_mul,abs_of_pos hd]
    have habs : |w.re|<1 := abs_lt.mpr hw
    nlinarith
  have hv : HarmonicOnNhd v U := fun w hw =>
    (harmonicAt_comp_const_add_smul_iff (x:ℂ) hd.ne').mpr (hu _ (hmap w hw))
  have hv0 : ∀w∈U,0≤v w := fun w hw => hn _ (hmap w hw)
  let w : ℂ := ((y/d:ℝ):ℂ)*I
  have hwK : w∈K := by
    refine ⟨y/d,⟨div_nonneg hy.1 hd.le,?_⟩,rfl⟩
    exact (div_le_iff₀ hd).mpr (by linarith [hy.2])
  have h2K : (2:ℂ)*I∈K := ⟨2,⟨by norm_num,le_rfl⟩,rfl⟩
  have hval := hcomp v hv hv0 w hwK ((2:ℂ)*I) h2K
  have hwval : (x:ℂ)+d • w=(x:ℂ)+(y:ℂ)*I := by
    dsimp only [w]
    simp only [real_smul,smul_eq_mul,Complex.ofReal_div]
    field_simp
  have h2val : (x:ℂ)+d • ((2:ℂ)*I)=(x:ℂ)+((2*d:ℝ):ℂ)*I := by
    simp only [real_smul,smul_eq_mul]
    push_cast
    ring
  change u ((x:ℂ)+d • w)≤C*u ((x:ℂ)+d • ((2:ℂ)*I)) at hval
  rw [hwval,h2val] at hval
  have hnonneg : 0≤u ((x:ℂ)+((2*d:ℝ):ℂ)*I) := by
    rw [←h2val]
    exact hv0 _ (hKU h2K)
  exact hval.trans (by nlinarith)

theorem gapStrip_subset_denjoy {K : Set ℝ} {x d : ℝ}
    (hgap : Disjoint K (Ioo (x-d) (x+d))) : gapStrip x d⊆(realCarrier K)ᶜ := by
  intro z hz hcarrier
  have hreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simpa using hcarrier.1)
  have hre : |z.re-x|<d := hz
  apply Set.disjoint_left.mp hgap hcarrier.2
  exact ⟨by linarith [(abs_lt.mp hre).1],by linarith [(abs_lt.mp hre).2]⟩

theorem exists_denjoy_vertical_lift_constant :
    ∃C : ℝ,1≤C ∧ ∀(K : Set ℝ) (x d : ℝ),0<d →
      Disjoint K (Ioo (x-d) (x+d)) → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (realCarrier K)ᶜ → (∀z∈(realCarrier K)ᶜ,0≤u z) →
      ∀y∈Icc (0:ℝ) (2*d),
        u ((x:ℂ)+(y:ℂ)*I)≤C*u ((x:ℂ)+((2*d:ℝ):ℂ)*I) := by
  obtain ⟨C,hC,hcomp⟩ := exists_strip_vertical_lift_constant
  exact ⟨C,hC,fun K x d hd hgap u hu hn y hy =>
    hcomp x d hd u (hu.mono (gapStrip_subset_denjoy hgap))
      (fun z hz => hn z (gapStrip_subset_denjoy hgap hz)) y hy⟩

#print axioms exists_strip_vertical_lift_constant
#print axioms gapStrip_subset_denjoy
#print axioms exists_denjoy_vertical_lift_constant

end Cantor.InverseSpectral.DirectCauchy
