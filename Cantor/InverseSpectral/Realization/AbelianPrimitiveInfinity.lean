module

public import Cantor.InverseSpectral.Realization.AbelianProductAsymptotic

/-! # Constructed infinity limits of the actual finite Abelian bilinear primitives

For every genuine Abelian row i<N, subtract the exact primitive of its
leading power. In the top row that primitive is the principal logarithm.
The proved integrable derivative error constructs one common limit through
the whole upper half-plane. No boundary-period identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Asymptotics Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def abelianBilinearLeadingPrimitive (_D : FiniteGapData N) (i : ℕ) (z : ℂ) : ℂ :=
  if i+1=N then Complex.log z else
    z^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)/(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)

theorem hasDerivAt_abelianBilinearLeadingPrimitive {i : ℕ} (hi : i<N)
    {z : ℂ} (hz : 0<z.im) :
    HasDerivAt (D.abelianBilinearLeadingPrimitive i)
      (z^(((i:ℝ)-(N:ℝ):ℝ):ℂ)) z := by
  change HasDerivAt (fun w : ℂ=>if i+1=N then Complex.log w else
    w^(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)/(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ))
      (z^(((i:ℝ)-(N:ℝ):ℝ):ℂ)) z
  have hslit : z∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  by_cases htop : i+1=N
  · have hcast : (i:ℝ)+1=(N:ℝ) := by exact_mod_cast htop
    have he : (((i:ℝ)-(N:ℝ):ℝ):ℂ)= -1 := by
      exact_mod_cast (show (i:ℝ)-(N:ℝ)= -1 by linarith)
    simp only [ite_eq_left htop,he,Complex.cpow_neg_one]
    simpa only [one_div,id_eq] using (hasDerivAt_id z).clog hslit
  · have hi' : (i:ℝ)+1<(N:ℝ) := by exact_mod_cast lt_of_le_of_ne (Nat.succ_le_of_lt hi) htop
    have hne : (((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)≠0 := by
      exact_mod_cast (show (i:ℝ)-(N:ℝ)+1≠0 by linarith)
    simp only [ite_eq_right htop]
    have hpow := (Complex.hasStrictDerivAt_cpow_const
      (c:=(((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)) hslit).hasDerivAt
    convert hpow.div_const (((i:ℝ)-(N:ℝ)+1:ℝ):ℂ) using 1
    have he : (((i:ℝ)-(N:ℝ)+1:ℝ):ℂ)-1=(((i:ℝ)-(N:ℝ):ℝ):ℂ) := by push_cast;ring
    rw [he]
    field_simp [hne]

theorem exists_tendsto_abelianBilinearPrimitive_remainder {i : ℕ} (hi : i<N) :
    ∃C : ℂ,Tendsto (fun z : ℂ=>D.abelianBilinearPrimitive i z-
      D.abelianBilinearLeadingPrimitive i z)
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 C) := by
  apply Cantor.InverseSpectral.exists_tendsto_primitive_atInfinity_of_isBigO
    (fun z hz=>(D.hasDerivAt_abelianBilinearPrimitive i hz).sub
      (D.hasDerivAt_abelianBilinearLeadingPrimitive hi hz))
    (S:=((i:ℝ)-(N:ℝ)-1/2)) ?_ (D.abelianBilinearProduct_sub_power_isBigO i)
  have hi' : (i:ℝ)+1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  linarith

#print axioms hasDerivAt_abelianBilinearLeadingPrimitive
#print axioms exists_tendsto_abelianBilinearPrimitive_remainder

end Cantor.InverseSpectral.Realization.FiniteGapData
