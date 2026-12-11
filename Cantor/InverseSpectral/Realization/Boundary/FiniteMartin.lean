module

public import Cantor.InverseSpectral.Realization.Boundary.EvenImaginaryReflection
public import Cantor.InverseSpectral.Realization.Boundary.HomogeneousDecay
public import Cantor.InverseSpectral.Realization.FiniteCombMapping
public import Cantor.Operators.FiniteBandSigns

/-! # The genuine continuous harmonic finite spectral Martin function

The function is the actual imaginary part of the constructed finite
spectral map, folded evenly across the real axis. Continuity, positivity,
zero spectral-boundary values and genuine harmonicity off the actual
finite-band spectrum are proved. Local Schwarz reflection uses the proved
vertical slit boundary values; no harmonic-extension oracle is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set UpperHalfPlane TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

def finiteMartin : ℂ→ℝ := evenImaginaryExtension D.finiteQuasimomentumExtension

theorem continuous_finiteMartin : Continuous D.finiteMartin :=
  continuous_evenImaginaryExtension D.continuousOn_finiteQuasimomentumExtension

theorem finiteMartin_eq_im {z : ℂ} (hz : 0≤z.im) :
    D.finiteMartin z=(D.finiteQuasimomentumExtension z).im := by
  simp only [finiteMartin,evenImaginaryExtension,upperFold_of_im_nonneg hz]

theorem finiteMartin_nonneg (z : ℂ) : 0≤D.finiteMartin z := by
  have hboundary (x : ℝ) : 0≤(D.finiteQuasimomentumBoundary x).im := by
    apply ge_of_tendsto (D.tendsto_finiteQuasimomentum_boundary x).im
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (D.finiteQuasimomentum_bijOn.mapsTo hq).2.1.le
  let w := upperFold z
  change 0≤(D.finiteQuasimomentumExtension w).im
  have hw : 0≤w.im := upperFold_im_nonneg z
  rcases eq_or_lt_of_le hw with heq | hpos
  · have hre : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [←heq])
    rw [hre,D.finiteQuasimomentumExtension_ofReal]
    exact hboundary _
  · rw [D.finiteQuasimomentumExtension_eq hpos]
    exact (D.finiteQuasimomentum_bijOn.mapsTo hpos).2.1.le

theorem finiteMartin_zero_on_spectrum {z : ℂ} (hz : z∈realCarrier D.finiteBands) :
    D.finiteMartin z=0 := by
  have hre : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [D.finiteMartin_eq_im hz.1.ge,hre,D.finiteQuasimomentumExtension_ofReal]
  obtain ⟨r,hr,hval⟩ := D.finiteBoundary_band_value hz.2.1
    (fun j hj => hz.2.2 (mem_iUnion.mpr ⟨j,hj⟩))
  simp [hval]

theorem harmonicOnNhd_finiteMartin :
    HarmonicOnNhd D.finiteMartin (realCarrier D.finiteBands)ᶜ := by
  have hd : DifferentiableOn ℂ D.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun _ hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  intro z hz
  by_cases hzim : z.im=0
  · have hzreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzim])
    have hband : z.re∉D.finiteBands := fun hx => hz ⟨hzim,hx⟩
    by_cases hzneg : z.re<0
    · have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω:={w : ℂ | w.re<0}) (isOpen_lt Complex.continuous_re continuous_const)
        (by intro w hw; simpa using hw) D.continuousOn_finiteQuasimomentumExtension hd
        (u:=0) (by
          intro w hw hwi
          have hwreal : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [hwreal,D.finiteQuasimomentumExtension_ofReal]
          obtain ⟨r,hr,hvalue⟩ := D.finiteBoundary_negative_value hw.le
          simp [hvalue])
      exact hM z hzneg
    · have hz0 : 0≤z.re := le_of_not_gt hzneg
      have hgap : ∃j : Fin N, z.re∈Ioo (D.left j) (D.right j) := by
        by_contra! hno
        exact hband ⟨hz0,by simpa only [mem_iUnion,not_exists] using hno⟩
      obtain ⟨j,hj⟩ := hgap
      have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω:={w : ℂ | w.re∈Ioo (D.left j) (D.right j)})
        (isOpen_Ioo.preimage Complex.continuous_re)
        (by intro w hw; simpa using hw) D.continuousOn_finiteQuasimomentumExtension hd
        (u:=D.finiteSlitBase j) (by
          intro w hw hwi
          have hwreal : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [hwreal,D.finiteQuasimomentumExtension_ofReal]
          exact (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hw)).1)
      exact hM z hj
  · have hM := harmonicOnNhd_evenImaginaryExtension
      (Ω:={w : ℂ | w.im≠0}) (isOpen_ne.preimage Complex.continuous_im)
      (by intro w hw; simpa using hw) D.continuousOn_finiteQuasimomentumExtension hd
      (u:=0) (by intro w hw hwi; exact False.elim (hw hwi))
    exact hM z hzim

#print axioms continuous_finiteMartin
#print axioms finiteMartin_eq_im
#print axioms finiteMartin_nonneg
#print axioms finiteMartin_zero_on_spectrum
#print axioms harmonicOnNhd_finiteMartin

end Cantor.InverseSpectral.Realization.FiniteGapData
