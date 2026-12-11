module

public import Cantor.EuclideanTensor.Unitary
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Products of genuine Euclidean Schwartz functions

The product and its Laplacian are constructed on the actual Euclidean product,
using the canonical Schwartz tensor product and the product orthonormal basis.
Reuse: Tau Ceti's `SchwartzMap.prodSMul` and Mathlib's directional derivatives
and product orthonormal bases, Apache-2.0, at the pinned canonical commits.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open MeasureTheory Cantor.Operators LineDeriv
open scoped SchwartzMap Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def schwartzProduct (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) : 𝓢(EuclideanProd E F,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.prodContinuousLinearEquiv 2 ℝ E F)
    (SchwartzMap.prodSMul f g)

@[simp] theorem schwartzProduct_apply (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ))
    (p : EuclideanProd E F) : schwartzProduct f g p=f p.fst*g p.snd := by
  simp [schwartzProduct,SchwartzMap.prodSMul_apply]

theorem lineDeriv_schwartzProduct_left (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (e : E) :
    ∂_{WithLp.toLp 2 (e,(0:F))} (schwartzProduct f g)=schwartzProduct (∂_{e} f) g := by
  simp [schwartzProduct,SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    SchwartzMap.lineDerivOp_prodSMul]

theorem lineDeriv_schwartzProduct_right (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (e : F) :
    ∂_{WithLp.toLp 2 ((0:E),e)} (schwartzProduct f g)=schwartzProduct f (∂_{e} g) := by
  simp [schwartzProduct,SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    SchwartzMap.lineDerivOp_prodSMul]

theorem laplacian_schwartzProduct (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    Δ (schwartzProduct f g)=schwartzProduct (Δ f) g+schwartzProduct f (Δ g) := by
  let b := stdOrthonormalBasis ℝ E
  let c := stdOrthonormalBasis ℝ F
  rw [SchwartzMap.laplacian_eq_sum (b.prod c),SchwartzMap.laplacian_eq_sum b,
    SchwartzMap.laplacian_eq_sum c,Fintype.sum_sum_type]
  simp only [OrthonormalBasis.prod_apply,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    LinearMap.inl_apply,LinearMap.inr_apply,lineDeriv_schwartzProduct_left,
    lineDeriv_schwartzProduct_right]
  ext p
  simp [schwartzProduct_apply,Finset.sum_mul,Finset.mul_sum]

theorem schwartzProduct_toLp (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    (schwartzProduct f g).toLp 2 volume =l2Product E F (f.toLp 2 volume) (g.toLp 2 volume) := by
  apply Lp.ext
  have hfg : ∀ᵐ p : E×F ∂(volume.prod volume), f.toLp 2 volume p.1=f p.1 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ:=(volume : Measure E)) (ν:=(volume : Measure F))).tendsto_ae (f.coeFn_toLp (p:=2) (μ:=volume))
  have hgg : ∀ᵐ p : E×F ∂(volume.prod volume), g.toLp 2 volume p.2=g p.2 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ:=(volume : Measure E)) (ν:=(volume : Measure F))).tendsto_ae (g.coeFn_toLp (p:=2) (μ:=volume))
  have hf := (volumePreserving_ofLp E F).quasiMeasurePreserving.tendsto_ae (hfg.and hgg)
  filter_upwards [(schwartzProduct f g).coeFn_toLp (p:=2) (μ:=volume),
    l2Product_ae E F (f.toLp 2 volume) (g.toLp 2 volume),hf] with p hp hprod hfg
  change f.toLp 2 volume p.fst=f p.fst ∧ g.toLp 2 volume p.snd=g p.snd at hfg
  rw [hp,hprod,schwartzProduct_apply,hfg.1,hfg.2]

#print axioms schwartzProduct
#print axioms laplacian_schwartzProduct
#print axioms schwartzProduct_toLp

end Cantor.EuclideanTensor

