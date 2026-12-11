module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.AdditiveTail
public import Cantor.InverseSpectral.Realization.Boundary.UnboundedComparison
public import Cantor.InverseSpectral.Realization.Boundary.HarmonicContinuation

/-! # The extracted finite gaps recover the actual physical spectral map

Even reflection gives a genuine harmonic function off the extracted
finite-band carrier. It has zero carrier boundary values and the actual
zero additive free-Martin tail. The proved unbounded comparison theorem
in both directions identifies it with the constructed finite spectral
Martin function. Holomorphic uniqueness and the fixed origin then
identify the full complex maps on the closed half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.SlitPrevertices

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane InnerProductSpace
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {N : ℕ} {D : Comb.Data (Fin N)} {F : ℂ → ℂ} (P : SlitPrevertices D F)
  (hposition : StrictMono D.position)
  (hFc : ContinuousOn F {z | 0 ≤ z.im})
  (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
  (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
  (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
  (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
    (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))

local notation "G" => P.toFiniteGapData hposition (D.monotone_re_real_boundary hFc hFd hFU hFas)

include hF0 hFinf

theorem even_imaginary_zero_on_carrier {z : ℂ} (hz : z ∈ realCarrier (G).finiteBands) :
    evenImaginaryExtension F z = 0 := by
  have heq : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [evenImaginaryExtension,upperFold_of_im_nonneg hz.1.ge,heq]
  have hzband : z.re ∈ Ici 0 \ ⋃ j, Ioo (P.left j) (P.right j) := by
    simpa only [FiniteGapData.finiteBands,toFiniteGapData] using hz.2
  exact (P.boundary_im_zero_iff hFc hFd hFU hF0 hFinf hzband.1).mpr hzband.2

theorem harmonicOnNhd_even_imaginary_carrier :
    HarmonicOnNhd (evenImaginaryExtension F) (realCarrier (G).finiteBands)ᶜ := by
  intro z hz
  by_cases hzim : z.im = 0
  · have hnot : z.re ∉ (G).finiteBands := fun hx => hz ⟨hzim,hx⟩
    change z.re ∉ Ici 0 \ ⋃ j, Ioo (P.left j) (P.right j) at hnot
    by_cases hzneg : z.re < 0
    · have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω := {w : ℂ | w.re < 0}) (isOpen_lt Complex.continuous_re continuous_const)
        (by intro w hw;simpa using hw) hFc hFd (u := 0) (by
          intro w hw hwi
          have heq : w = (w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [heq]
          exact (D.real_boundary_axes hFc hFd hFU hF0 hFinf).1 _ hw.le)
      exact hM z hzneg
    · have hnonneg : 0 ≤ z.re := le_of_not_gt hzneg
      have hgap : ∃ j : Fin N, z.re ∈ Ioo (P.left j) (P.right j) := by
        by_contra! hno
        apply hnot
        exact ⟨hnonneg,by simpa only [mem_iUnion,not_exists] using hno⟩
      obtain ⟨j,hj⟩ := hgap
      have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω := {w : ℂ | w.re ∈ Ioo (P.left j) (P.right j)})
        (isOpen_Ioo.preimage Complex.continuous_re)
        (by intro w hw;simpa using hw) hFc hFd (u := D.position j) (by
          intro w hw hwi
          have heq : w = (w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [heq]
          exact (P.fiber j _).mpr (Ioo_subset_Icc_self hw))
      exact hM z hj
  · have hM := harmonicOnNhd_evenImaginaryExtension
      (Ω := {w : ℂ | w.im ≠ 0}) (isOpen_ne.preimage Complex.continuous_im)
      (by intro w hw;simpa using hw) hFc hFd (u := 0)
      (by intro w hw hwi;exact False.elim (hw hwi))
    exact hM z hzim

theorem even_imaginary_eq_finiteMartin (z : ℂ) :
    evenImaginaryExtension F z = (G).finiteMartin z := by
  have hM := P.harmonicOnNhd_even_imaginary_carrier hposition hFc hFd hFU hF0 hFinf hFas
  have hcont := continuous_evenImaginaryExtension hFc
  have htail : Tendsto (fun z => evenImaginaryExtension F z-(G).finiteMartin z)
      (cobounded ℂ) (𝓝 0) := by
    have h := (D.tendsto_even_imaginary_sub_freeMartin hFc hFd hFU hF0 hFinf hFas).sub
      (G).tendsto_finiteMartin_sub_freeMartin
    convert h using 1
    · funext z
      ring
    · simp
  have hzero (z : ℂ) (hz : z ∈ realCarrier (G).finiteBands) :
      evenImaginaryExtension F z-(G).finiteMartin z = 0 := by
    rw [P.even_imaginary_zero_on_carrier hposition hFc hFd hFU hF0 hFinf hFas hz,
      (G).finiteMartin_zero_on_spectrum hz,sub_self]
  have hu := subharmonic_nonpos_of_zero_cobounded (isClosed_realCarrier (G).isClosed_finiteBands)
    (hM.sub (G).harmonicOnNhd_finiteMartin).subharmonicOn (hcont.sub (G).continuous_finiteMartin)
    (fun z hz => le_of_eq (hzero z hz)) htail
  have hl := subharmonic_nonpos_of_zero_cobounded (isClosed_realCarrier (G).isClosed_finiteBands)
    ((G).harmonicOnNhd_finiteMartin.sub hM).subharmonicOn ((G).continuous_finiteMartin.sub hcont)
    (fun z hz => by
      change (G).finiteMartin z-evenImaginaryExtension F z ≤ 0
      linarith [hzero z hz]) (by
      change Tendsto (fun z => (G).finiteMartin z-evenImaginaryExtension F z) (cobounded ℂ) (𝓝 0)
      simpa only [neg_sub,neg_zero] using htail.neg)
  have huz : evenImaginaryExtension F z-(G).finiteMartin z ≤ 0 := hu z
  have hlz : (G).finiteMartin z-evenImaginaryExtension F z ≤ 0 := hl z
  linarith

theorem eqOn_actual_finiteQuasimomentum : EqOn F (G).finiteQuasimomentumExtension {z | 0 ≤ z.im} := by
  have hdG : DifferentiableOn ℂ (G).finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => ((G).hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  let K : ℂ → ℂ := fun z => F z-(G).finiteQuasimomentumExtension z
  have hK : AnalyticOnNhd ℂ K upperHalfPlaneSet :=
    (hFd.sub hdG).analyticOnNhd isOpen_upperHalfPlaneSet
  have hKim : ∀ z ∈ upperHalfPlaneSet, (K z).im = 0 := by
    intro z hz
    have heq := P.even_imaginary_eq_finiteMartin hposition hFc hFd hFU hF0 hFinf hFas z
    rw [evenImaginaryExtension,upperFold_of_im_nonneg (le_of_lt (show 0 < z.im from hz)),
      (G).finiteMartin_eq_im (le_of_lt (show 0 < z.im from hz))] at heq
    exact sub_eq_zero.mpr heq
  obtain ⟨k,hk⟩ := hK.eq_const_of_im_eq_const hKim isOpen_upperHalfPlaneSet
    ⟨⟨I,by simp⟩,(convex_halfSpace_im_gt 0).isPreconnected⟩
  have hkc : ContinuousOn K {z | 0 ≤ z.im} := hFc.sub (G).continuousOn_finiteQuasimomentumExtension
  have hclosed := Data.eqOn_closed_halfplane_of_eqOn_upper hkc continuousOn_const hk
  have hkzero := hclosed (show (0:ℂ) ∈ {z | 0 ≤ z.im} by simp)
  have hk0 : k = 0 := by simpa only [K,hF0,(G).finiteQuasimomentumExtension_zero,sub_zero] using hkzero.symm
  intro z hz
  have h := hclosed hz
  change F z-(G).finiteQuasimomentumExtension z = k at h
  exact sub_eq_zero.mp (h.trans hk0)

#print axioms even_imaginary_zero_on_carrier
#print axioms harmonicOnNhd_even_imaginary_carrier
#print axioms even_imaginary_eq_finiteMartin
#print axioms eqOn_actual_finiteQuasimomentum

end Cantor.InverseSpectral.Comb.SlitPrevertices
