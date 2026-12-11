module

public import Cantor.ThinSpectrum.IDS.Flow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Actual transfer locality

Equality of potentials on the closed interval traversed by a transfer implies
equality of those transfers. This uses canonical ODE uniqueness on that actual
interval, with an operator-norm bound obtained from compactness.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set TauCeti IDS

theorem linearODE_eqOn_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : ℝ → X →L[ℝ] X} (hM : Continuous M) {a b : ℝ} {u v : ℝ → X}
    (huc : Continuous u) (hvc : Continuous v)
    (hu : ∀ t∈Ico a b, HasDerivAt u (M t (u t)) t)
    (hv : ∀ t∈Ico a b, HasDerivAt v (M t (v t)) t)
    (h0 : u a=v a) : EqOn u v (Icc a b) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn
  let K : NNReal := ⟨max B 0,le_max_right _ _⟩
  have hlip (t : ℝ) (ht : t∈Ico a b) : LipschitzOnWith K (M t) Set.univ := by
    have hnorm : ‖M t‖₊ ≤ K := by
      exact_mod_cast (hB t (Ico_subset_Icc_self ht)).trans (le_max_left B 0)
    exact ((M t).lipschitzWith.weaken hnorm).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right hlip huc.continuousOn
    (fun t ht => (hu t ht).hasDerivWithinAt) (fun _ _ => mem_univ _)
    hvc.continuousOn (fun t ht => (hv t ht).hasDerivWithinAt)
    (fun _ _ => mem_univ _) h0

theorem firstOrderFlow_eqOn_of_potential_eqOn {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (E : ℝ) {L : ℝ}
    (heq : EqOn V W (Icc 0 L)) (v : PhaseSpace) :
    EqOn (fun t => firstOrderFlow V E t v) (fun t => firstOrderFlow W E t v) (Icc 0 L) := by
  have hM := continuous_coefficient_time hV E
  have hN := continuous_coefficient_time hW E
  have hdV (t : ℝ) := hasDerivAt_dysonSeriesLeft_apply hM v t
  have hdW (t : ℝ) := hasDerivAt_dysonSeriesLeft_apply hN v t
  apply linearODE_eqOn_Icc hM
    (continuous_iff_continuousAt.mpr fun t => (hdV t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hdW t).continuousAt)
    (fun t _ => hdV t)
  · intro t ht
    have hc : coefficient V E t=coefficient W E t := by
      apply ContinuousLinearMap.ext
      intro z
      rw [coefficient_apply,coefficient_apply,heq (Ico_subset_Icc_self ht)]
    rw [hc]
    exact hdW t
  · simp

theorem realFundamental_eq_of_potential_eqOn {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (E : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (heq : EqOn V W (Icc 0 L)) : realFundamental V E L=realFundamental W E L := by
  have h1 := firstOrderFlow_eqOn_of_potential_eqOn hV hW E heq (1,0) ⟨hL,le_rfl⟩
  have h2 := firstOrderFlow_eqOn_of_potential_eqOn hV hW E heq (0,1) ⟨hL,le_rfl⟩
  dsimp only at h1 h2
  rw [firstOrderFlow_apply hV,firstOrderFlow_apply hW] at h1 h2
  simp only [mul_one,mul_zero,add_zero,zero_add] at h1 h2
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h2
  · exact congrArg Prod.snd h1
  · exact congrArg Prod.snd h2

theorem realFundamental_add_shift {V : ℝ → ℝ} (hV : Continuous V) (E t s : ℝ) :
    realFundamental V E (t+s)=
      realFundamental (fun x => V (x+s)) E t*realFundamental V E s := by
  have hVs : Continuous (fun x => V (x+s)) := hV.comp (continuous_id.add continuous_const)
  have hI := hill_re_eq_flow hVs ((isHillSolution_hillWI (-V) (E:ℂ)).comp_add s) t
  have hII := hill_re_eq_flow hVs ((isHillSolution_hillWII (-V) (E:ℂ)).comp_add s) t
  rw [firstOrderFlow_apply hVs] at hI hII
  simp only [deriv_comp_add_const,zero_add] at hI hII
  ext i j
  fin_cases i <;> fin_cases j
  · simpa only [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! congrArg Prod.fst hI
  · simpa only [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! congrArg Prod.fst hII
  · simpa only [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! congrArg Prod.snd hI
  · simpa only [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] using! congrArg Prod.snd hII

theorem realTransfer_eq_shifted_fundamental {V : ℝ → ℝ}
    (hV : Continuous V) (E t s : ℝ) :
    realTransfer V E t s=realFundamental (fun x => V (x+s)) E (t-s) := by
  have hdet : IsUnit (realFundamental V E s).det := by
    rw [det_realFundamental hV]
    exact isUnit_one
  have ht : t=(t-s)+s := by ring
  conv_lhs => rw [realTransfer,ht,realFundamental_add_shift hV]
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hdet,mul_one]

theorem realTransfer_eq_of_potential_eqOn {V W : ℝ → ℝ}
    (hV : Continuous V) (hW : Continuous W) (E : ℝ) {s t : ℝ} (hst : s≤t)
    (heq : EqOn V W (Icc s t)) : realTransfer V E t s=realTransfer W E t s := by
  rw [realTransfer_eq_shifted_fundamental hV,realTransfer_eq_shifted_fundamental hW]
  apply realFundamental_eq_of_potential_eqOn
    (hV.comp (continuous_id.add continuous_const))
    (hW.comp (continuous_id.add continuous_const)) E (sub_nonneg.mpr hst)
  intro x hx
  change V (x+s)=W (x+s)
  exact heq ⟨by linarith [hx.1],by linarith [hx.2]⟩

#print axioms linearODE_eqOn_Icc
#print axioms firstOrderFlow_eqOn_of_potential_eqOn
#print axioms realFundamental_eq_of_potential_eqOn
#print axioms realFundamental_add_shift
#print axioms realTransfer_eq_shifted_fundamental
#print axioms realTransfer_eq_of_potential_eqOn

end Cantor.ThinSpectrum
