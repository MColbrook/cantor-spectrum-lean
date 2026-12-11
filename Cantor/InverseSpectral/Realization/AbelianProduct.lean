module

public import Cantor.InverseSpectral.Realization.AbelianBoundary
public import Cantor.InverseSpectral.Realization.FiniteSlitImages

/-! # The actual finite Abelian bilinear integrand

Its imaginary boundary value on each gap is exactly the signed slit base
times the physical Abelian density. The angular pullback cancels the true
endpoint square-root singularity. The primitive is an actual wedge integral.
The global bilinear period identity is a subsequent integration step.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def abelianBilinearProduct (i : ℕ) (z : ℂ) : ℂ :=
  D.finiteQuasimomentum z*D.abelianDifferential i z

def abelianBilinearPrimitive (i : ℕ) (z : ℂ) : ℂ :=
  wedgeIntegral I z (D.abelianBilinearProduct i)

theorem differentiableOn_abelianBilinearProduct (i : ℕ) :
    DifferentiableOn ℂ (D.abelianBilinearProduct i) upperHalfPlaneSet := by
  apply DifferentiableOn.mul _ (D.differentiableOn_abelianDifferential i)
  intro z hz
  exact (D.hasDerivAt_finiteQuasimomentum hz).differentiableAt.differentiableWithinAt

theorem hasDerivAt_abelianBilinearPrimitive (i : ℕ) {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (D.abelianBilinearPrimitive i) (D.abelianBilinearProduct i z) z :=
  (D.differentiableOn_abelianBilinearProduct i).hasDerivAt_wedgeIntegral_upperHalfPlane ⟨I,by simp⟩ hz

theorem tendsto_abelianBilinearProduct_gap_im (i : ℕ) (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    Tendsto (fun z : ℂ=>(D.abelianBilinearProduct i z).im)
      (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (-D.criticalGapSign j*D.finiteSlitBase j*x^i*
        schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x)) := by
  have hpow : Tendsto (fun z : ℂ=>z^i) (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 ((x:ℂ)^i)) :=
    (continuousAt_id.pow i).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (D.abelianBilinearProduct i)
      (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.finiteQuasimomentumBoundary x*((x:ℂ)^i*
        (-I*(D.criticalGapSign j:ℂ)*
          (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ))))) :=
    (D.tendsto_finiteQuasimomentum_boundary x).mul
      (hpow.mul (D.tendsto_inverseCurveRoot_gap j hx))
  have hre := (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hx)).1
  have hvalue : (D.finiteQuasimomentumBoundary x*((x:ℂ)^i*
      (-I*(D.criticalGapSign j:ℂ)*
        (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ)))).im=
      -D.criticalGapSign j*D.finiteSlitBase j*x^i*
        schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x := by
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hre]
    ring
  have him : Tendsto (fun z : ℂ=>(D.abelianBilinearProduct i z).im)
      (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 (D.finiteQuasimomentumBoundary x*((x:ℂ)^i*
        (-I*(D.criticalGapSign j:ℂ)*
          (schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x:ℂ)))).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  rw [hvalue] at him
  exact him

theorem tendsto_abelianBilinearProduct_node_im (i : ℕ) (j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) :
    Tendsto (fun z : ℂ=>(D.abelianBilinearProduct i z).im*
      ((D.right j-D.left j)*Real.sin theta/2))
      (𝓝[upperHalfPlaneSet] (D.node j theta:ℂ))
      (𝓝 (-D.criticalGapSign j*D.finiteSlitBase j*
        (D.node j theta)^i*D.branchWeight j theta)) := by
  have hlim := (D.tendsto_abelianBilinearProduct_gap_im i j
    (D.node_mem_Ioo_of_angle j htheta.1 htheta.2)).mul_const
      ((D.right j-D.left j)*Real.sin theta/2)
  have hvalue : (-D.criticalGapSign j*D.finiteSlitBase j*(D.node j theta)^i*
      schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent (D.node j theta))*
        ((D.right j-D.left j)*Real.sin theta/2)=
      -D.criticalGapSign j*D.finiteSlitBase j*(D.node j theta)^i*D.branchWeight j theta := by
    linear_combination (-D.criticalGapSign j*D.finiteSlitBase j*(D.node j theta)^i)*
      (D.abelianSCDensity_node_pullback j htheta)
  simpa only [hvalue] using hlim

#print axioms differentiableOn_abelianBilinearProduct
#print axioms hasDerivAt_abelianBilinearPrimitive
#print axioms tendsto_abelianBilinearProduct_gap_im
#print axioms tendsto_abelianBilinearProduct_node_im

end Cantor.InverseSpectral.Realization.FiniteGapData
