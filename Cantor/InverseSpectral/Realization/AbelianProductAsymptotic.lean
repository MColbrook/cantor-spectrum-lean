module

public import Cantor.InverseSpectral.Realization.AbelianProduct
public import Cantor.InverseSpectral.FiniteQuasimomentumRemainder
public import Cantor.InverseSpectral.PrimitiveAsymptotic
public import Mathlib.Analysis.Asymptotics.Ring

/-! # Actual infinity remainder of the finite Abelian bilinear integrand

The first-kind integrand has leading term z^(i-N). Its error has the
integrable exponent i-N-1/2 whenever i<N. All estimates concern the actual
finite spectral map and actual hyperelliptic branch.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Asymptotics Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

theorem isBigO_cpow_cpow_of_le {a b : ℝ} (hab : a≤b) :
    (fun z : ℂ=>z^(a:ℂ))=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^(b:ℂ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [((eventually_cobounded_le_norm (1:ℝ)).filter_mono inf_le_left)] with z hz
  simp only [Complex.norm_cpow_real,one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hz hab

theorem mul_isBigO_cpow {f g : ℂ→ℂ} {a b : ℝ}
    (hf : f=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet] (fun z : ℂ=>z^(a:ℂ)))
    (hg : g=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet] (fun z : ℂ=>z^(b:ℂ))) :
    (fun z=>f z*g z)=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^((a+b:ℝ):ℂ)) := by
  apply (hf.mul hg).congr' Filter.EventuallyEq.rfl
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
  have hz0 : z≠0 := by intro heq;simpa [heq] using hz
  rw [Complex.ofReal_add,Complex.cpow_add _ _ hz0]

end Cantor.InverseSpectral

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Asymptotics Bornology Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem sum_abelianExponent :
    (∑u : Option (Fin N×Fin 3),D.abelianExponent u)= -(N:ℝ)-1/2 := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,abelianExponent,Fin.sum_univ_succ]
  ring

theorem inverseCurveRoot_isBigO :
    D.inverseCurveRoot=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^((-(N:ℝ)-1/2:ℝ):ℂ)) := by
  have hlim := tendsto_schwarzChristoffelIntegrand_div_cpow_atInfinity
    D.criticalPrevertex D.abelianExponent
  rw [D.sum_abelianExponent] at hlim
  apply isBigO_of_div_tendsto_nhds _ 1 hlim
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz hzero
  exact False.elim ((fun heq=>by simpa [heq] using hz : z≠0)
    ((Complex.cpow_eq_zero_iff _ _).mp hzero).1)

theorem inverseCurveRoot_sub_power_isBigO :
    (fun z : ℂ=>D.inverseCurveRoot z-z^((-(N:ℝ)-1/2:ℝ):ℂ))
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
        (fun z : ℂ=>z^((-(N:ℝ)-3/2:ℝ):ℂ)) := by
  let S : ℝ := -(N:ℝ)-1/2
  have hrel := isBigO_schwarzChristoffelIntegrand_div_cpow_sub_one_atInfinity
    D.criticalPrevertex D.abelianExponent
  rw [D.sum_abelianExponent] at hrel
  have hrel' : (fun z : ℂ=>D.inverseCurveRoot z/z^(S:ℂ)-1)
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet] (fun z : ℂ=>z^((-1:ℝ):ℂ)) := by
    simpa only [S,inverseCurveRoot,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.cpow_neg_one] using hrel
  have hmul := Cantor.InverseSpectral.mul_isBigO_cpow hrel'
    (isBigO_refl (fun z : ℂ=>z^(S:ℂ)) (cobounded ℂ⊓𝓟 upperHalfPlaneSet))
  apply hmul.congr' ?_ ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
    have hz0 : z≠0 := by intro heq;simpa [heq] using hz
    have hp0 : z^(S:ℂ)≠0 := fun h=>hz0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
    change (D.inverseCurveRoot z/z^(S:ℂ)-1)*z^(S:ℂ)=
      D.inverseCurveRoot z-z^(S:ℂ)
    field_simp [hp0] <;> ring
  · filter_upwards [] with z
    congr 1
    dsimp [S]
    push_cast
    ring

theorem abelianBilinearProduct_sub_power_isBigO (i : ℕ) :
    (fun z : ℂ=>D.abelianBilinearProduct i z-z^(((i:ℝ)-(N:ℝ):ℝ):ℂ))
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
        (fun z : ℂ=>z^(((i:ℝ)-(N:ℝ)-1/2:ℝ):ℂ)) := by
  obtain ⟨C,hC⟩ := D.exists_tendsto_finiteQuasimomentum_sub_sqrt
  have hrem : (fun z : ℂ=>D.finiteQuasimomentum z-z^((1/2:ℝ):ℂ))
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet] (fun z : ℂ=>z^((0:ℝ):ℂ)) := by
    simpa using isBigO_const_of_tendsto hC (one_ne_zero : (1:ℂ)≠0)
  have hpow : (fun z : ℂ=>z^i)=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
      (fun z : ℂ=>z^((i:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_natCast,Complex.cpow_natCast] using
      (isBigO_refl (fun z : ℂ=>z^i) (cobounded ℂ⊓𝓟 upperHalfPlaneSet))
  have hfirst := Cantor.InverseSpectral.mul_isBigO_cpow
    (Cantor.InverseSpectral.mul_isBigO_cpow hrem hpow) D.inverseCurveRoot_isBigO
  have hsecond := Cantor.InverseSpectral.mul_isBigO_cpow
    (Cantor.InverseSpectral.mul_isBigO_cpow
      (isBigO_refl (fun z : ℂ=>z^((1/2:ℝ):ℂ)) (cobounded ℂ⊓𝓟 upperHalfPlaneSet)) hpow)
    D.inverseCurveRoot_sub_power_isBigO
  have hfirst' : (fun z : ℂ=>(D.finiteQuasimomentum z-z^((1/2:ℝ):ℂ))*z^i*D.inverseCurveRoot z)
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
        (fun z : ℂ=>z^(((i:ℝ)-(N:ℝ)-1/2:ℝ):ℂ)) := by
    convert hfirst using 1
    ext z
    congr 1
    push_cast
    ring
  have hsecond' : (fun z : ℂ=>z^((1/2:ℝ):ℂ)*z^i*
      (D.inverseCurveRoot z-z^((-(N:ℝ)-1/2:ℝ):ℂ)))
      =O[cobounded ℂ⊓𝓟 upperHalfPlaneSet]
        (fun z : ℂ=>z^(((i:ℝ)-(N:ℝ)-1/2:ℝ):ℂ)) := by
    apply hsecond.trans
    apply Cantor.InverseSpectral.isBigO_cpow_cpow_of_le
    linarith
  apply (hfirst'.add hsecond').congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalfPlaneSet)] with z hz
  have hz0 : z≠0 := by intro heq;simpa [heq] using hz
  have hpower : z^((1/2:ℝ):ℂ)*z^i*z^((-(N:ℝ)-1/2:ℝ):ℂ)=
      z^(((i:ℝ)-(N:ℝ):ℝ):ℂ) := by
    rw [←Complex.cpow_natCast z i,←Complex.cpow_add _ _ hz0,←Complex.cpow_add _ _ hz0]
    congr 1
    push_cast
    ring
  dsimp only [abelianBilinearProduct,abelianDifferential]
  linear_combination -hpower

#print axioms sum_abelianExponent
#print axioms inverseCurveRoot_isBigO
#print axioms inverseCurveRoot_sub_power_isBigO
#print axioms abelianBilinearProduct_sub_power_isBigO

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.InverseSpectral.isBigO_cpow_cpow_of_le
#print axioms Cantor.InverseSpectral.mul_isBigO_cpow
