module

public import Cantor.Operators.CircleSplittingWeight
public import Cantor.Operators.PeriodicMultiplicityBridge
public import Cantor.Operators.PeriodicMonodromy

/-! Actual identity monodromy constructs two genuine real periodic L²
eigenfunctions with distinct initial values. They are the actual classical
fundamental solutions, passed through the exact proved H² domain bridge. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance identityEdgeEigenfunctions_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

theorem hillSolution_periodic_of_identity_monodromy {P : ℝ → ℝ} (hP : Continuous P)
    {T : ℝ} (hper : Function.Periodic P T) (energy : ℝ)
    (hmon : Cantor.ThinSpectrum.realFundamental P energy T = 1)
    {w : ℝ → ℂ} (hw : IsHillSolution (-P) (energy : ℂ) w) : Function.Periodic w T := by
  have hb := hillSolution_realFundamental_cauchy hP energy T hw
  rw [hmon] at hb
  norm_num at hb
  have hQper : Function.Periodic (-P) T := fun x => congrArg Neg.neg (hper x)
  have hb' : w T = (1 : ℂ)*w 0 ∧ deriv w T = (1 : ℂ)*deriv w 0 := by
    simpa only [one_mul] using And.intro hb.1.symm hb.2.symm
  have h := (hw.forall_add_eq_mul_iff hP.neg hQper (1 : ℂ)).mpr hb'
  intro x
  simpa only [one_mul] using h x

variable {T : ℝ} [Fact (0 < T)]

theorem exists_realPeriodic_eigenfunction_of_real_hillSolution (V : C(AddCircle T, ℝ))
    (energy : ℝ) (w : ℝ → ℂ)
    (hw : IsHillSolution (fun x : ℝ => -V x) (energy : ℂ) w)
    (hper : Function.Periodic w T) (him : ∀ x, (w x).im = 0) :
    ∃ f : C(AddCircle T, ℝ), (∀ x : ℝ, (f x : ℂ) = w x) ∧
      realPeriodicClass f ∈ eigenKernel (periodicSchrodinger T V) (energy : ℂ) := by
  obtain ⟨a, ha, hae⟩ := periodicH2_of_hillSolution V energy w hw hper
  let f : C(AddCircle T, ℝ) :=
    ⟨fun x => (periodicH2Value (T := T) a x).re, (periodicH2Value (T := T) a).continuous.re⟩
  have hF : complexPeriodicPotential f = periodicH2Value (T := T) a := by
    ext x
    refine Quotient.inductionOn x fun y => ?_
    change (((periodicH2Value (T := T) a y).re : ℝ) : ℂ) = periodicH2Value (T := T) a y
    rw [ha y]
    exact ofReal_re_eq_of_im_zero (him y)
  have hclass : realPeriodicClass f = inclusion zero_le_two a := by
    rw [realPeriodicClass, hF, periodicH2Value_class]
  refine ⟨f, ?_, ?_⟩
  · intro x
    exact (congrArg (fun F : C(AddCircle T, ℂ) => F x) hF).trans (ha x)
  · rw [hclass]
    have hdom : inclusion zero_le_two a ∈ (periodicSchrodinger T V).domain :=
      (mem_periodicSchrodinger_domain_iff V _).mpr ⟨a, rfl⟩
    exact LinearPMap.mem_ker_subScalar_iff.mpr
      ⟨hdom, (periodicSchrodinger_apply_inclusion V a hdom).trans hae⟩

theorem exists_real_eigenfunction_pair_of_identity_monodromy (V : C(AddCircle T, ℝ))
    (energy : ℝ)
    (hmon : Cantor.ThinSpectrum.realFundamental (fun x : ℝ => V x) energy T = 1) :
    ∃ f g : C(AddCircle T, ℝ), f 0 = 0 ∧ g 0 = 1 ∧ f ≠ 0 ∧
      realPeriodicClass f ∈ eigenKernel (periodicSchrodinger T V) (energy : ℂ) ∧
      realPeriodicClass g ∈ eigenKernel (periodicSchrodinger T V) (energy : ℂ) := by
  let P : ℝ → ℝ := fun x => V x
  have hP : Continuous P := V.continuous.comp (AddCircle.continuous_mk' T)
  have hper : Function.Periodic P T := fun x => by simp [P]
  have hQ : -P = (fun x : ℝ => -V x) := by funext x; rfl
  let fsol := hillWII (-P) (energy : ℂ)
  let gsol := hillWI (-P) (energy : ℂ)
  have hfsol : IsHillSolution (-P) (energy : ℂ) fsol := isHillSolution_hillWII _ _
  have hgsol : IsHillSolution (-P) (energy : ℂ) gsol := isHillSolution_hillWI _ _
  have hfper := hillSolution_periodic_of_identity_monodromy hP hper energy hmon hfsol
  have hgper := hillSolution_periodic_of_identity_monodromy hP hper energy hmon hgsol
  obtain ⟨f, hf, hfEig⟩ := exists_realPeriodic_eigenfunction_of_real_hillSolution V energy fsol
    (hQ ▸ hfsol) hfper (fun x => hillWII_ofReal_im hP.neg energy x)
  obtain ⟨g, hg, hgEig⟩ := exists_realPeriodic_eigenfunction_of_real_hillSolution V energy gsol
    (hQ ▸ hgsol) hgper (fun x => hillWI_ofReal_im hP.neg energy x)
  refine ⟨f, g, ?_, ?_, ?_, hfEig, hgEig⟩
  · have h := hf 0
    change (f 0 : ℂ) = hillWII (-P) (energy : ℂ) 0 at h
    simpa only [hillWII_zero, Complex.ofReal_eq_zero] using h
  · have h := hg 0
    change (g 0 : ℂ) = hillWI (-P) (energy : ℂ) 0 at h
    rw [hillWI_zero hP.neg] at h
    exact_mod_cast h
  · intro hfzero
    have hsolzero : fsol = 0 := by
      funext x
      rw [← hf x, hfzero]
      rfl
    have hd : deriv fsol 0 = 1 := deriv_hillWII_zero hP.neg (energy : ℂ)
    rw [hsolzero] at hd
    norm_num at hd

end Cantor.Operators

#print axioms Cantor.Operators.hillSolution_periodic_of_identity_monodromy
#print axioms Cantor.Operators.exists_real_eigenfunction_pair_of_identity_monodromy
