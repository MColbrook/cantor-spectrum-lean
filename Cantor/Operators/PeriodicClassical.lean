module

public import Cantor.Operators.PeriodicMultiplication

/-!
# Classical and Sobolev periodic second derivatives

The actual periodic H² operator is connected to classical C² loops in both
directions. The regularity statements use the canonical weak/classical
derivative correspondence, not an assumed eigenfunction regularity theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] NormedSpace.toModule

local instance periodicClassical_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

/-- The genuine continuous value of a periodic H² function. -/
def periodicH2Value (a : CircleSobolev 2 ℂ) : C(AddCircle T, ℂ) :=
  toContinuousMap T (by norm_num : (1 : ℝ) / 2 < 2) a

/-- Its genuine continuous first derivative. -/
def periodicH2FirstDerivative (a : CircleSobolev 2 ℂ) : C(AddCircle T, ℂ) :=
  toContinuousMap T (by norm_num : (1 : ℝ) / 2 < 1)
    (derivative T (by norm_num : (1 : ℝ) + 1 ≤ 2) a)

theorem periodicH2Value_hasDerivAt (a : CircleSobolev 2 ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => periodicH2Value (T := T) a y)
      (periodicH2FirstDerivative (T := T) a x) x :=
  hasDerivAt_toContinuousMap T (by norm_num : (1 : ℝ) / 2 < 1)
    (by norm_num : (1 : ℝ) + 1 ≤ 2) a x

theorem periodicH2Value_class (a : CircleSobolev 2 ℂ) :
    ofContinuousMap T (periodicH2Value (T := T) a) = inclusion zero_le_two a :=
  ofContinuousMap_toContinuousMap T (by norm_num) a

/-- Any actual periodic classical C² loop belongs to periodic H², and its
operator Laplacian is the negative of its ordinary second derivative. -/
theorem exists_periodicH2_of_classical_derivatives (F G H : C(AddCircle T, ℂ))
    (hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F y) (G x) x)
    (hG : ∀ x : ℝ, HasDerivAt (fun y : ℝ => G y) (H x) x) :
    ∃ a : CircleSobolev 2 ℂ, periodicH2Value (T := T) a = F ∧
      periodicH2FirstDerivative (T := T) a = G ∧
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a = -ofContinuousMap T H := by
  obtain ⟨a₁, haF, haD⟩ := exists_toContinuousMap_eq_and_derivative_eq T F G hF
  obtain ⟨b₁, hbG, hbD⟩ := exists_toContinuousMap_eq_and_derivative_eq T G H hG
  have hbi : inclusion (zero_le_one : (0 : ℝ) ≤ 1) b₁ = ofContinuousMap T G := by
    rw [← ofContinuousMap_toContinuousMap T (by norm_num) b₁, hbG]
  have hcoeff (n : ℤ) :
      b₁.coeff n = (2 * Real.pi * Complex.I * n / T : ℂ) • a₁.coeff n := by
    have h := congrArg (fun b : CircleSobolev 0 ℂ => b.coeff n) (hbi.trans haD.symm)
    simpa only [coeff_inclusion, coeff_derivative] using h
  obtain ⟨c, hci, hcd⟩ := exists_inclusion_eq_and_derivative_eq T a₁ b₁ hcoeff
  have h12 : (1 : ℝ) + 1 = 2 := by norm_num
  let a : CircleSobolev 2 ℂ :=
    ⟨c.coeff, by simpa only [h12] using c.memℓp_weight_smul_coeff⟩
  have hai : inclusion (by norm_num : (1 : ℝ) ≤ 2) a = a₁ := by
    apply CircleSobolev.ext
    funext n
    simpa only [coeff_inclusion] using
      congrArg (fun b : CircleSobolev 1 ℂ => b.coeff n) hci
  have had : derivative T (by norm_num : (1 : ℝ) + 1 ≤ 2) a = b₁ := by
    apply CircleSobolev.ext
    funext n
    simpa only [coeff_derivative] using
      congrArg (fun b : CircleSobolev 1 ℂ => b.coeff n) hcd
  refine ⟨a, ?_, ?_, ?_⟩
  · change toContinuousMap T (by norm_num) a = F
    rw [← haF]
    apply (toContinuousMap_eq_iff T _ a _).mpr
    intro n
    simpa only [fourierCoeff_toContinuousMap, coeff_inclusion] using
      congrArg (fun b : CircleSobolev 1 ℂ => b.coeff n) hai.symm
  · change toContinuousMap T (by norm_num) (derivative T (by norm_num) a) = G
    rw [had]
    exact hbG
  · rw [laplacian_eq_neg_derivative_comp_derivative T
      (by norm_num : (0 : ℝ) + 1 ≤ 1) (by norm_num : (1 : ℝ) + 1 ≤ 2)]
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    rw [had, hbD]

/-- The common-domain differential action of the actual periodic operator. -/
def periodicH2SchrodingerAction (V : C(AddCircle T, ℝ)) (a : CircleSobolev 2 ℂ) :
    PeriodicL2 :=
  laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a +
    periodicPotentialOp V (inclusion zero_le_two a)

theorem periodicSchrodinger_apply_inclusion (V : C(AddCircle T, ℝ))
    (a : CircleSobolev 2 ℂ)
    (ha : inclusion zero_le_two a ∈ (periodicSchrodinger T V).domain) :
    periodicSchrodinger T V ⟨inclusion zero_le_two a, ha⟩ =
      periodicH2SchrodingerAction V a := by
  have hb : inclusion zero_le_two a ∈ (laplacianRealization ℂ T).domain :=
    periodicSchrodinger_domain V ▸ ha
  change periodicPotentialOp V (inclusion zero_le_two a) +
    laplacianRealization ℂ T ⟨inclusion zero_le_two a, hb⟩ =
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a +
        periodicPotentialOp V (inclusion zero_le_two a)
  rw [laplacianRealization_apply_inclusion]
  exact add_comm _ _

/-- Every eigenfunction of the genuine periodic H² operator is an actual
classical C² solution of u''=(V−λ)u, with the canonical C¹ representative. -/
theorem periodicH2_eigenfunction_classical (V : C(AddCircle T, ℝ)) (energy : ℝ)
    (a : CircleSobolev 2 ℂ)
    (ha : periodicH2SchrodingerAction V a = (energy : ℂ) • inclusion zero_le_two a)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => periodicH2FirstDerivative (T := T) a y)
      (((V x : ℂ) - (energy : ℂ)) * periodicH2Value (T := T) a x) x := by
  let d : CircleSobolev 1 ℂ := derivative T (by norm_num : (1 : ℝ) + 1 ≤ 2) a
  have hd : derivative T (by norm_num : (0 : ℝ) + 1 ≤ 1) d =
      periodicPotentialOp V (inclusion zero_le_two a) -
        (energy : ℂ) • inclusion zero_le_two a := by
    change laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a +
      periodicPotentialOp V (inclusion zero_le_two a) =
        (energy : ℂ) • inclusion zero_le_two a at ha
    rw [laplacian_eq_neg_derivative_comp_derivative T
      (by norm_num : (0 : ℝ) + 1 ≤ 1) (by norm_num : (1 : ℝ) + 1 ≤ 2)] at ha
    simp only [neg_apply, ContinuousLinearMap.comp_apply] at ha
    change -derivative T (by norm_num : (0 : ℝ) + 1 ≤ 1) d +
      periodicPotentialOp V (inclusion zero_le_two a) =
        (energy : ℂ) • inclusion zero_le_two a at ha
    exact eq_sub_iff_add_eq.mpr (neg_add_eq_iff_eq_add.mp ha).symm
  let g : C(AddCircle T, ℂ) :=
    complexPeriodicPotential V * periodicH2Value (T := T) a -
      (energy : ℂ) • periodicH2Value (T := T) a
  have hdg : derivative T (by norm_num : (0 : ℝ) + 1 ≤ 1) d = ofContinuousMap T g := by
    rw [hd, ← periodicH2Value_class (T := T) a, periodicPotentialOp_ofContinuousMap,
      ← map_smul, ← map_sub]
  have h := hasDerivAt_toContinuousMap_of_derivative_eq T d g hdg x
  simpa only [d, g, periodicH2FirstDerivative, complexPeriodicPotential,
    ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, sub_mul] using h

end Cantor.Operators

#print axioms Cantor.Operators.exists_periodicH2_of_classical_derivatives
#print axioms Cantor.Operators.periodicH2_eigenfunction_classical
