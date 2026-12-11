module

public import Cantor.MainAssembly.OriginalInverse
public import Cantor.EuclideanTensor.ConstantShiftCorollaries

/-! # The paper's literal prescribed transition and spectral translation

The actual main construction is applied with eta/L, and the already
proved genuine L2 unitary dilation is then applied to its potential.
Adding a constant translates the actual continuum spectrum, its minimum,
and the transition. AP and pure absolute continuity are retained.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.EuclideanTensor
open scoped BoundedContinuousFunction Pointwise BigOperators

theorem image_affine_Ici {L : ℝ} (hL : 0<L) (a t : ℝ) :
    (fun x : ℝ=>L*x+a) '' Ici t=Ici (L*t+a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change L*t+a≤L*x+a
    have hh := mul_le_mul_of_nonneg_left hx hL.le
    linarith
  · intro hy
    change L*t+a≤y at hy
    refine ⟨(y-a)/L,?_,?_⟩
    · apply (le_div_iff₀ hL).mpr
      nlinarith
    · field_simp
      <;> ring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem actual_dilated_transition_spectrum (V : X→ᵇℝ) {C : Set ℝ}
    (hs : schrodingerSpectrum V=C∪Ici 1) {L : ℝ} (hL : 0<L) :
    schrodingerSpectrum (energyDilatedPotential X L V)=
      (fun t : ℝ=>L*t) '' C∪Ici L := by
  rw [schrodingerSpectrum_energy_dilation X L hL V,hs,Set.image_union]
  have hi := image_affine_Ici hL 0 1
  simpa only [add_zero,mul_one] using congrArg (fun s : Set ℝ=>(fun t : ℝ=>L*t) '' C∪s) hi

theorem actual_affine_transition_spectrum (V : X→ᵇℝ) {C : Set ℝ}
    (hs : schrodingerSpectrum V=C∪Ici 1) {L : ℝ} (hL : 0<L) (a : ℝ) :
    schrodingerSpectrum (energyDilatedPotential X L V+BoundedContinuousFunction.const X a)=
      (fun t : ℝ=>L*t+a) '' C∪Ici (L+a) := by
  rw [schrodingerSpectrum_dilation_add_constant X L hL V a,hs,Set.image_union,
    image_affine_Ici hL a 1,mul_one]

theorem isLeast_affine_transition {C : Set ℝ} (hC : C⊆Icc 0 1) (hC0 : 0∈C)
    {L : ℝ} (hL : 0<L) (a : ℝ) :
    IsLeast ((fun t : ℝ=>L*t+a) '' C∪Ici (L+a)) a := by
  refine ⟨Or.inl ⟨0,hC0,by ring⟩,?_⟩
  rintro y (⟨x,hx,rfl⟩|hy)
  · have hp : 0≤L*x := mul_nonneg hL.le (hC hx).1
    linarith
  · exact (by linarith : a≤L+a).trans hy

theorem exists_actual_prescribed_transition
    {k : ℕ} (hk : 1≤k) {eta epsilon L : ℝ}
    (heta : 0<eta) (hepsilon : 0<epsilon) (hepsilon1 : epsilon<1) (hL : 0<L) :
    ∃u w : ℝ→ᵇℝ,∃V : EuclideanSpace ℝ (Fin (k+1))→ᵇℝ,∃C : Set ℝ,
      Cantor.LimitPeriodic u ∧ Cantor.BohrAlmostPeriodic w ∧
      V=energyDilatedPotential (EuclideanSpace ℝ (Fin (k+1))) L (Cantor.repeatedSeparatedPotential u w k) ∧
      (∀x,V x=L*Cantor.repeatedSeparatedPotential u w k (Real.sqrt L • x)) ∧
      Cantor.BohrAlmostPeriodic V ∧ ‖V‖<eta ∧
      ‖V‖=L*‖Cantor.repeatedSeparatedPotential u w k‖ ∧
      schrodingerSpectrum V=(fun t : ℝ=>L*t) '' C∪Ici L ∧ SchrodingerPureAC V ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
      C⊆Icc 0 1 ∧ 0∈C ∧ 1∈C ∧ ENNReal.ofReal (1-epsilon)<volume C ∧
      (∀x∈C,∀r : ℝ,0<r → r≤1 →
        ENNReal.ofReal ((7/32:ℝ)*r)≤volume (C∩Ioo (x-r) (x+r))) ∧
      ∀a : ℝ,
        IsLeast (schrodingerSpectrum (V+BoundedContinuousFunction.const _ a)) a ∧
        schrodingerSpectrum (V+BoundedContinuousFunction.const _ a)=
          (fun t : ℝ=>L*t+a) '' C∪Ici (L+a) ∧
        Cantor.BohrAlmostPeriodic (V+BoundedContinuousFunction.const _ a) ∧
        SchrodingerPureAC (V+BoundedContinuousFunction.const _ a) ∧
        ‖V+BoundedContinuousFunction.const _ a‖<eta+|a| := by
  obtain ⟨u,w,C,hu,hw,hAP,hNorm,hSpec,hAC,hCn,hCc,hCp,hCnd,hCsub,hC0,hC1,hCm,hCd⟩ :=
    main_construction_from_inverse_proof inverse_realization_statement hk
      (div_pos heta hL) hepsilon hepsilon1
  let V := energyDilatedPotential (EuclideanSpace ℝ (Fin (k+1))) L (Cantor.repeatedSeparatedPotential u w k)
  have hVN : ‖V‖=L*‖Cantor.repeatedSeparatedPotential u w k‖ :=
    norm_energyDilatedPotential _ L hL _
  have hVlt : ‖V‖<eta := by
    rw [hVN]
    have hh := mul_lt_mul_of_pos_left hNorm hL
    have he : L*(eta/L)=eta := by field_simp
    exact hh.trans_eq he
  have hVAP : Cantor.BohrAlmostPeriodic V := bohrAlmostPeriodic_energyDilatedPotential _ L hL _ hAP
  have hVAC : SchrodingerPureAC V := schrodingerPureAC_energy_dilation _ L hL _ hAC
  refine ⟨u,w,V,C,hu,hw,rfl,(fun _=>rfl),hVAP,hVlt,hVN,
    actual_dilated_transition_spectrum _ hSpec hL,hVAC,hCn,hCc,hCp,hCnd,hCsub,hC0,hC1,hCm,hCd,?_⟩
  intro a
  have hs : schrodingerSpectrum (V+BoundedContinuousFunction.const _ a)=
      (fun t : ℝ=>L*t+a) '' C∪Ici (L+a) := actual_affine_transition_spectrum _ hSpec hL a
  refine ⟨hs.symm ▸ isLeast_affine_transition hCsub hC0 hL a,hs,
    bohrAlmostPeriodic_add_constant _ V a hVAP,schrodingerPureAC_add_constant _ V a hVAC,?_⟩
  exact (norm_add_constant_le _ V a).trans_lt (by linarith)

#print axioms image_affine_Ici
#print axioms actual_dilated_transition_spectrum
#print axioms actual_affine_transition_spectrum
#print axioms isLeast_affine_transition
#print axioms exists_actual_prescribed_transition

end Cantor.MainAssembly
