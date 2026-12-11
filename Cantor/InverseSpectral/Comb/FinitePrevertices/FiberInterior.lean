module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.FiberEndpoints
public import Cantor.InverseSpectral.Realization.Boundary.EvenImaginaryReflection
public import Cantor.InverseSpectral.HomogeneousPW.LocalHarnack

/-! # The interior of an actual slit fiber has positive height

The imaginary part extends evenly and harmonically across each open
slit-position fiber, by actual Schwarz reflection. Nonnegativity and the
canonical Harnack inequality compare each real point to an interior
upper-half-plane point, where the actual map has positive imaginary
part. This excludes internal returns to the slit base.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane InnerProductSpace
open Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem slit_interval_interior_im_pos {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) {j : J} {a b x : ℝ}
    (hfiber : ∀ t : ℝ, (F (t:ℂ)).re = D.position j ↔ t ∈ Icc a b)
    (hx : x ∈ Ioo a b) : 0 < (F (x:ℂ)).im := by
  let d : ℝ := min (x-a) (b-x)/2
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hda : d ≤ x-a := by dsimp [d];linarith [min_le_left (x-a) (b-x),lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  have hdb : d ≤ b-x := by dsimp [d];linarith [min_le_right (x-a) (b-x),lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  let U : Set ℂ := gapStrip x d
  have hUo : IsOpen U := isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
  have hUsym : MapsTo conj U U := by
    intro z hz
    simpa only [U,gapStrip,mem_setOf_eq,Complex.conj_re] using hz
  have hline : ∀ z ∈ U, z.im = 0 → (F z).re = D.position j := by
    intro z hz hzi
    have hre : z.re ∈ Icc a b := by
      have hnear : |z.re-x| < d := hz
      constructor <;> linarith [(abs_lt.mp hnear).1,(abs_lt.mp hnear).2]
    have heq : (z.re:ℂ) = z := Complex.ext rfl (by simpa using hzi.symm)
    simpa only [heq] using (hfiber z.re).mpr hre
  have hharm : HarmonicOnNhd (evenImaginaryExtension F) U :=
    harmonicOnNhd_evenImaginaryExtension hUo hUsym hFc hFd hline
  have hnonneg : ∀ z ∈ U, 0 ≤ evenImaginaryExtension F z := by
    intro z hz
    have hcl : F (upperFold z) ∈ closure D.domain :=
      D.mapsTo_closed_halfplane_closure hFc hFU (upperFold_im_nonneg z)
    rw [D.closure_domain] at hcl
    exact hcl.2
  obtain ⟨C,hC,hcomp⟩ := exists_strip_harnack_constant (r := 0) le_rfl (by norm_num)
  have hcompare := hcomp x d hd (evenImaginaryExtension F) hharm hnonneg (x:ℂ)
    (by simp : (x:ℂ) ∈ closedBall (x:ℂ) (d*0))
  have hz : (x:ℂ)+(d:ℂ)*I ∈ upperHalfPlaneSet := by simpa using hd
  have hpositive : 0 < evenImaginaryExtension F ((x:ℂ)+(d:ℂ)*I) := by
    rw [evenImaginaryExtension,upperFold_of_im_nonneg (le_of_lt (show 0 < ((x:ℂ)+(d:ℂ)*I).im from hz))]
    exact (hFU.mapsTo hz).2.1
  have hvalue : evenImaginaryExtension F (x:ℂ) = (F (x:ℂ)).im := by
    rw [evenImaginaryExtension,upperFold_of_im_nonneg (by simp)]
  rw [hvalue] at hcompare
  nlinarith

#print axioms slit_interval_interior_im_pos

end Cantor.InverseSpectral.Comb.Data
