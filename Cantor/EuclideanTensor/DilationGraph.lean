module

public import Cantor.EuclideanTensor.Dilation
public import Cantor.EuclideanTensor.OperatorScale

/-! Full actual H² Schrödinger graph under the genuine normalized dilation. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory Filter Topology
open scoped BoundedContinuousFunction SchwartzMap Laplacian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potentialOp_dilationL2Equiv (a : ℝ) (ha : 0<a) (V : E→ᵇℝ) (f : L2Space E) :
    potentialOp (quadraticDilationPotential E a V) (dilationL2Equiv E a ha f)=
      (a^2:ℂ) • dilationL2Equiv E a ha (potentialOp V f) := by
  apply Lp.ext
  have hp := (Measure.quasiMeasurePreserving_smul (volume:Measure E) ha.ne').ae_eq_comp
    (potentialOp_ae V f)
  filter_upwards [potentialOp_ae (quadraticDilationPotential E a V) (dilationL2Equiv E a ha f),
    dilationL2Equiv_ae E a ha f,dilationL2Equiv_ae E a ha (potentialOp V f),hp,
    Lp.coeFn_smul (a^2:ℂ) (dilationL2Equiv E a ha (potentialOp V f))] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h4
  rw [h1,h2,h5,Pi.smul_apply,h3,h4,quadraticDilationPotential_apply]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.real_smul,smul_eq_mul]
  ring

theorem freeLaplacian_dilation_schwartz (a : ℝ) (ha : 0<a) (phi : 𝓢(E,ℂ)) :
    freeLaplacian E ⟨(dilationSchwartz E a ha phi).toLp 2 volume,schwartz_mem_h2Domain _ _⟩=
      (a^2:ℂ) • dilationL2Equiv E a ha
        (freeLaplacian E ⟨phi.toLp 2 volume,schwartz_mem_h2Domain _ _⟩) := by
  rw [freeLaplacian_schwartz,freeLaplacian_schwartz,map_neg,
    dilationL2Equiv_schwartz,laplacian_dilationSchwartz]
  have hmap := map_smul (SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure E)) (a^2)
    (dilationSchwartz E a ha (Δ phi))
  simp only [SchwartzMap.toLpCLM_apply] at hmap
  rw [hmap]
  rw [←Complex.ofReal_pow,smul_neg]
  simpa only using!
    congrArg Neg.neg (IsScalarTower.algebraMap_smul ℂ (a^2)
      ((dilationSchwartz E a ha (Δ phi)).toLp 2 volume)).symm

theorem schrodinger_dilation_schwartz (a : ℝ) (ha : 0<a) (V : E→ᵇℝ) (phi : 𝓢(E,ℂ)) :
    schrodinger (quadraticDilationPotential E a V)
      ⟨(dilationSchwartz E a ha phi).toLp 2 volume,schwartz_mem_h2Domain _ _⟩=
      (a^2:ℂ) • dilationL2Equiv E a ha
        (schrodinger V ⟨phi.toLp 2 volume,schwartz_mem_h2Domain _ _⟩) := by
  change freeLaplacian E ⟨(dilationSchwartz E a ha phi).toLp 2 volume,schwartz_mem_h2Domain _ _⟩+
    potentialOp (quadraticDilationPotential E a V) ((dilationSchwartz E a ha phi).toLp 2 volume)=
      (a^2:ℂ) • dilationL2Equiv E a ha
        (freeLaplacian E ⟨phi.toLp 2 volume,schwartz_mem_h2Domain _ _⟩+
          potentialOp V (phi.toLp 2 volume))
  rw [freeLaplacian_dilation_schwartz,←dilationL2Equiv_schwartz,
    potentialOp_dilationL2Equiv,map_add,smul_add]

theorem schrodinger_dilation_graph (a : ℝ) (ha : 0<a) (V : E→ᵇℝ)
    (f : (schrodinger V).domain) :
    (dilationL2Equiv E a ha f.1,(a^2:ℂ) • dilationL2Equiv E a ha (schrodinger V f)) ∈
      (schrodinger (quadraticDilationPotential E a V)).graph := by
  obtain ⟨phi,hphi,hact⟩ := exists_schwartz_graph_approximation E V f
  have hvalU := (dilationL2Equiv E a ha).continuous.continuousAt.tendsto.comp hphi
  have hactU := ((dilationL2Equiv E a ha).continuous.continuousAt.tendsto.comp hact).const_smul (a^2:ℂ)
  apply (schrodinger_isClosed E (quadraticDilationPotential E a V)).mem_of_tendsto
    (hvalU.prodMk_nhds hactU)
  apply Eventually.of_forall
  intro n
  exact (schrodinger (quadraticDilationPotential E a V)).mem_graph_iff.mpr
    ⟨⟨(dilationSchwartz E a ha (phi n)).toLp 2 volume,schwartz_mem_h2Domain _ _⟩,
      (dilationL2Equiv_schwartz E a ha (phi n)).symm,
      schrodinger_dilation_schwartz E a ha V (phi n)⟩

theorem schrodinger_quadraticDilation_conj (a : ℝ) (ha : 0<a) (V : E→ᵇℝ) :
    schrodinger (quadraticDilationPotential E a V)=
      ((a^2:ℂ) • schrodinger V).conj
        ((dilationL2Equiv E a ha).toContinuousLinearEquiv : L2Space E≃ₗ[ℂ]L2Space E) := by
  symm
  have hAs : IsSelfAdjoint ((a^2:ℂ) • schrodinger V) :=
    by simpa only [Complex.ofReal_pow] using
      selfAdjoint_real_scale (schrodinger V) (schrodinger_isSelfAdjoint E V)
        (a:=a^2) (pow_ne_zero 2 ha.ne')
  apply LinearPMap.eq_of_le_of_isSelfAdjoint (hAs.conj (dilationL2Equiv E a ha))
    (schrodinger_isSelfAdjoint E (quadraticDilationPotential E a V))
  apply LinearPMap.le_graph_iff.mp
  rintro ⟨p1,p2⟩ hp
  have hp' := (LinearPMap.mem_graph_conj_iff (A:=((a^2:ℂ) • schrodinger V))
    (e:=((dilationL2Equiv E a ha).toContinuousLinearEquiv : L2Space E≃ₗ[ℂ]L2Space E))).mp hp
  obtain ⟨f,hf1,hf2⟩ := ((a^2:ℂ) • schrodinger V).mem_graph_iff.mp hp'
  have hfdom : f.1 ∈ (schrodinger V).domain := by
    simpa only [LinearPMap.smul_domain] using f.2
  have h := schrodinger_dilation_graph E a ha V
    ⟨f.1,hfdom⟩
  have hv : dilationL2Equiv E a ha f.1=p1 := by
    rw [hf1]
    exact (dilationL2Equiv E a ha).apply_symm_apply _
  have hg : (a^2:ℂ) • dilationL2Equiv E a ha (schrodinger V ⟨f.1,hfdom⟩)=p2 := by
    rw [←map_smul]
    have hterm : ((a^2:ℂ) • schrodinger V) f=(a^2:ℂ) • schrodinger V ⟨f.1,hfdom⟩ := by
      rw [LinearPMap.smul_apply]
      rfl
    rw [←hterm,hf2]
    exact (dilationL2Equiv E a ha).apply_symm_apply _
  simpa only [hv,hg] using! h

#print axioms schrodinger_dilation_graph
#print axioms schrodinger_quadraticDilation_conj

end Cantor.EuclideanTensor
