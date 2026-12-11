module

public import Cantor.Operators.SchwartzCore
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# Actual Schrödinger transport by real Euclidean linear isometries

The unitary is constructed by the genuine volume-preserving pullback. The
Schwartz Laplacian identity uses the mapped orthonormal basis and Mathlib's
actual directional derivative composition theorem. The full H² graph follows
from the proved Schwartz graph core and closedness, without a supplied domain
or differential intertwining hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Cantor.Operators

open MeasureTheory Filter Set LineDeriv
open scoped BoundedContinuousFunction SchwartzMap Laplacian Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def isometryL2Equiv (e : E ≃ₗᵢ[ℝ] F) : L2Space E ≃ₗᵢ[ℂ] L2Space F :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ e.symm.measurePreserving e.measurePreserving
    (Eventually.of_forall fun x => e.symm_apply_apply x)

theorem isometryL2Equiv_ae (e : E ≃ₗᵢ[ℝ] F) (f : L2Space E) :
    isometryL2Equiv e f =ᵐ[volume] fun y => f (e.symm y) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ e.symm.measurePreserving e.measurePreserving
    (Eventually.of_forall fun x => e.symm_apply_apply x) f

def isometryPotential (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ) : F →ᵇ ℝ :=
  V.compContinuous ⟨e.symm,e.symm.continuous⟩

def schwartzIsometry (e : E ≃ₗᵢ[ℝ] F) (phi : 𝓢(E,ℂ)) : 𝓢(F,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv phi

@[simp] theorem schwartzIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (phi : 𝓢(E,ℂ)) (y : F) :
    schwartzIsometry e phi y = phi (e.symm y) := rfl

theorem isometryL2Equiv_schwartz (e : E ≃ₗᵢ[ℝ] F) (phi : 𝓢(E,ℂ)) :
    isometryL2Equiv e (phi.toLp 2 volume) = (schwartzIsometry e phi).toLp 2 volume := by
  apply Lp.ext
  have hp := e.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae
    (phi.coeFn_toLp (p := 2) (μ := volume))
  filter_upwards [isometryL2Equiv_ae e (phi.toLp 2 volume),hp,
    (schwartzIsometry e phi).coeFn_toLp (p := 2) (μ := volume)] with y hy hp hphi
  exact hy.trans (hp.trans hphi.symm)

theorem laplacian_schwartzIsometry (e : E ≃ₗᵢ[ℝ] F) (phi : 𝓢(E,ℂ)) :
    Δ (schwartzIsometry e phi) = schwartzIsometry e (Δ phi) := by
  let b := stdOrthonormalBasis ℝ F
  rw [SchwartzMap.laplacian_eq_sum b,SchwartzMap.laplacian_eq_sum (b.map e.symm)]
  simp only [schwartzIsometry,SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    map_sum,OrthonormalBasis.map_apply]
  rfl

theorem isometryL2Equiv_potentialOp (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ) (f : L2Space E) :
    isometryL2Equiv e (potentialOp V f) =
      potentialOp (isometryPotential e V) (isometryL2Equiv e f) := by
  apply Lp.ext
  have hp := e.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae (potentialOp_ae V f)
  filter_upwards [isometryL2Equiv_ae e (potentialOp V f),isometryL2Equiv_ae e f,
    potentialOp_ae (isometryPotential e V) (isometryL2Equiv e f),hp] with y hy hf hpot hp
  rw [hy,hpot,hf]
  exact hp

theorem schrodinger_schwartz_isometry (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ)
    (phi : 𝓢(E,ℂ)) :
    schrodinger (isometryPotential e V)
        ⟨(schwartzIsometry e phi).toLp 2 volume,schwartz_mem_h2Domain F (schwartzIsometry e phi)⟩ =
      isometryL2Equiv e (schrodinger V ⟨phi.toLp 2 volume,schwartz_mem_h2Domain E phi⟩) := by
  change freeLaplacian F
      ⟨(schwartzIsometry e phi).toLp 2 volume,schwartz_mem_h2Domain F (schwartzIsometry e phi)⟩ +
      potentialOp (isometryPotential e V) ((schwartzIsometry e phi).toLp 2 volume) =
    isometryL2Equiv e (freeLaplacian E
      ⟨phi.toLp 2 volume,schwartz_mem_h2Domain E phi⟩ + potentialOp V (phi.toLp 2 volume))
  rw [freeLaplacian_schwartz,freeLaplacian_schwartz,map_add,map_neg,
    isometryL2Equiv_potentialOp,isometryL2Equiv_schwartz,isometryL2Equiv_schwartz,
    laplacian_schwartzIsometry]

/-- Full actual H² graph transport, proved by Schwartz graph approximation. -/
theorem schrodinger_isometry_graph_forward (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ)
    (f : (schrodinger V).domain) :
    (isometryL2Equiv e (f:L2Space E),isometryL2Equiv e (schrodinger V f)) ∈
      (schrodinger (isometryPotential e V)).graph := by
  obtain ⟨phi,hphi,hact⟩ := exists_schwartz_graph_approximation E V f
  have hvalU := (isometryL2Equiv e).continuous.continuousAt.tendsto.comp hphi
  have hactU := (isometryL2Equiv e).continuous.continuousAt.tendsto.comp hact
  apply (schrodinger_isClosed F (isometryPotential e V)).mem_of_tendsto
    (hvalU.prodMk_nhds hactU)
  apply Eventually.of_forall
  intro n
  exact (schrodinger (isometryPotential e V)).mem_graph_iff.mpr
    ⟨⟨(schwartzIsometry e (phi n)).toLp 2 volume,
      schwartz_mem_h2Domain F (schwartzIsometry e (phi n))⟩,
      (isometryL2Equiv_schwartz e (phi n)).symm,schrodinger_schwartz_isometry e V (phi n)⟩

@[simp] theorem isometryL2Equiv_symm (e : E ≃ₗᵢ[ℝ] F) :
    isometryL2Equiv e.symm = (isometryL2Equiv e).symm := by
  symm
  exact Lp.compMeasurePreservingₗᵢEquiv_symm ℂ
    e.symm.measurePreserving e.measurePreserving
    (Eventually.of_forall fun x => e.symm_apply_apply x)
    e.measurePreserving e.symm.measurePreserving
    (Eventually.of_forall fun x => e.apply_symm_apply x)
    (Eventually.of_forall fun _ => rfl)

@[simp] theorem isometryPotential_symm (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ) :
    isometryPotential e.symm (isometryPotential e V) = V := by
  ext x
  simp [isometryPotential]

/-- Exact transport of the entire graph, in both directions. -/
theorem schrodinger_isometry_graph_iff (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ)
    (f g : L2Space E) :
    (isometryL2Equiv e f,isometryL2Equiv e g) ∈
        (schrodinger (isometryPotential e V)).graph ↔
      (f,g) ∈ (schrodinger V).graph := by
  constructor
  · intro h
    obtain ⟨x,hx,hy⟩ := (schrodinger (isometryPotential e V)).mem_graph_iff.mp h
    have hback := schrodinger_isometry_graph_forward e.symm (isometryPotential e V) x
    rw [hx,hy] at hback
    simpa only [isometryPotential_symm,isometryL2Equiv_symm,
      LinearIsometryEquiv.symm_apply_apply] using hback
  · intro h
    obtain ⟨x,hx,hy⟩ := (schrodinger V).mem_graph_iff.mp h
    have hforward := schrodinger_isometry_graph_forward e V x
    simpa only [hx,hy] using hforward

theorem schrodinger_isometry_domain_iff (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ)
    (f : L2Space E) :
    isometryL2Equiv e f ∈ (schrodinger (isometryPotential e V)).domain ↔
      f ∈ (schrodinger V).domain := by
  constructor
  · intro hf
    let k := schrodinger (isometryPotential e V) ⟨isometryL2Equiv e f,hf⟩
    have hpair :
        (isometryL2Equiv e f,isometryL2Equiv e ((isometryL2Equiv e).symm k)) ∈
          (schrodinger (isometryPotential e V)).graph := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (schrodinger (isometryPotential e V)).mem_graph ⟨isometryL2Equiv e f,hf⟩
    have hs := (schrodinger_isometry_graph_iff e V f ((isometryL2Equiv e).symm k)).mp hpair
    obtain ⟨x,hx,_⟩ := (schrodinger V).mem_graph_iff.mp hs
    change (x:L2Space E) = f at hx
    exact hx ▸ x.2
  · intro hf
    have hpair := schrodinger_isometry_graph_forward e V ⟨f,hf⟩
    obtain ⟨x,hx,_⟩ := (schrodinger (isometryPotential e V)).mem_graph_iff.mp hpair
    change (x:L2Space F) = isometryL2Equiv e f at hx
    exact hx ▸ x.2

theorem schrodinger_isometry_apply (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ)
    (f : (schrodinger V).domain) :
    schrodinger (isometryPotential e V)
        ⟨isometryL2Equiv e (f:L2Space E),
          (schrodinger_isometry_domain_iff e V (f:L2Space E)).mpr f.2⟩ =
      isometryL2Equiv e (schrodinger V f) := by
  obtain ⟨x,hx,hy⟩ := (schrodinger (isometryPotential e V)).mem_graph_iff.mp
    (schrodinger_isometry_graph_forward e V f)
  have hxeq : x =
      ⟨isometryL2Equiv e (f:L2Space E),
        (schrodinger_isometry_domain_iff e V (f:L2Space E)).mpr f.2⟩ :=
    Subtype.ext hx
  rw [← hxeq]
  exact hy

/-- Canonical conjugacy of the actual operators, including their full domains. -/
theorem schrodinger_isometry_conj (e : E ≃ₗᵢ[ℝ] F) (V : E →ᵇ ℝ) :
    schrodinger (isometryPotential e V) = (schrodinger V).conj
      ((isometryL2Equiv e).toContinuousLinearEquiv : L2Space E ≃ₗ[ℂ] L2Space F) := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rcases p with ⟨f,g⟩
  rw [LinearPMap.mem_graph_conj_iff]
  have h := schrodinger_isometry_graph_iff e V
    ((isometryL2Equiv e).symm f) ((isometryL2Equiv e).symm g)
  simpa only [LinearIsometryEquiv.apply_symm_apply,
    ← ContinuousLinearEquiv.toLinearEquiv_symm,ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv] using h

end Cantor.Operators

#print axioms Cantor.Operators.isometryL2Equiv
#print axioms Cantor.Operators.laplacian_schwartzIsometry
#print axioms Cantor.Operators.schrodinger_isometry_graph_forward
#print axioms Cantor.Operators.schrodinger_isometry_graph_iff
#print axioms Cantor.Operators.schrodinger_isometry_domain_iff
#print axioms Cantor.Operators.schrodinger_isometry_apply
#print axioms Cantor.Operators.schrodinger_isometry_conj
