module

public import Cantor.Operators.CirclePotentialLift
public import Cantor.Operators.PeriodicMultiplicityBridge
public import Cantor.Operators.MonodromyPerturbationContinuity
public import Cantor.ThinSpectrum.IDS.Gap
public import Cantor.ThinSpectrum.DoubleEdgeReduction

/-!
# Actual small gap opening at identity monodromy

The perturbation is an actual real continuous multiplication potential. Its
proved nonscalar compression splits the actual rank-two eigenvalue into two
and excludes all other periodic spectral values in the chosen window. Actual
joint monodromy continuity excludes the opposite edge sign. The proved phase
Rolle argument makes the interval between the two edges a genuine gap. A
small constant shift places the prescribed energy inside that actual gap.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance identityGap_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.ThinSpectrum

open Set Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem exists_small_resolvent_perturbation_at_identity (V : ℝ →ᵇ ℝ) {T energy epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon)
    (hmon : realFundamental V energy T=1) :
    ∃ U : ℝ →ᵇ ℝ, Function.Periodic (U : ℝ → ℝ) T ∧ ‖U-V‖ < epsilon ∧
      energy∉schrodingerSpectrum U := by
  classical
  let : Fact (0 < T) := ⟨hT⟩
  let F : C(AddCircle T,ℝ) := ⟨hper.lift,continuous_coinduced_dom.mpr V.continuous⟩
  have hFcoe : (fun x : ℝ => F x)=(V : ℝ → ℝ) := by funext x; exact hper.lift_coe x
  have hFlift : liftCirclePotential F=V := liftCirclePotential_eq_of_coe F V (congrFun hFcoe)
  have hFmon : realFundamental (fun x : ℝ => F x) energy T=1 := by rw [hFcoe]; exact hmon
  obtain ⟨W,hWnorm,hnonscalar⟩ :=
    exists_small_nonscalar_multiplication_at_identity F energy hFmon (by norm_num : (0:ℝ)<1)
  let A := periodicSchrodinger T F
  let B := periodicPotentialOp W
  have hA := periodicSchrodinger_isSelfAdjoint F
  have hcompact := periodicSchrodinger_hasCompactResolvent F
  have hB := periodicPotentialOp_symmetric W
  have htr : realFundamental V energy T 0 0+realFundamental V energy T 1 1=2 := by
    rw [hmon]
    norm_num
  obtain ⟨delta,hdelta,hrectangle⟩ := exists_trace_rectangle_above_neg_two V.continuous
    (liftCirclePotential W).continuous T energy htr
  let L := eigenComplementInverseNorm A hA (energy:ℂ)
  have hL : 0 ≤ L := norm_nonneg _
  let r := min (delta/2) (min (epsilon/4) (1/(4*(L+1))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrdelta : r ≤ delta/2 := min_le_left _ _
  have hrepsilon : r ≤ epsilon/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrsmall : eigenComplementInverseNorm A hA (energy:ℂ)*r < 1/2 := by
    have hb : r ≤ 1/(4*(L+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 4*(L+1))).mp hb
    change L*r < 1/2
    nlinarith
  obtain ⟨s0,hs0,hsplit⟩ := nonscalar_rankTwo_split_in_window A hA hcompact energy B hB hnonscalar
    (periodicSchrodinger_eigenKernel_finrank_le_two F energy) r hr hrsmall
  let budget := min s0 (min delta (epsilon/4))
  have hbudget : 0 < budget := by dsimp [budget]; positivity
  let s := budget/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsb : s < budget := by dsimp [s]; linarith
  have hss0 : s < s0 := hsb.trans_le (min_le_left _ _)
  have hsdelta : s < delta := hsb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsepsilon : s < epsilon/4 := hsb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e1,e2,he12,hnear1,hnear2,he1,he2,_hsimple1,_hsimple2,hexhaust⟩ := hsplit s hs hss0
  let Fnew := F+s • W
  let Vnew := V+s • liftCirclePotential W
  have hVnewLift : Vnew=liftCirclePotential Fnew := by
    rw [liftCirclePotential_add,liftCirclePotential_real_smul,hFlift]
  have hVnewfun : (fun x : ℝ => Fnew x)=(Vnew : ℝ → ℝ) := by rw [hVnewLift]; rfl
  have hVnewExplicit : (Vnew : ℝ → ℝ)=(fun x => V x+s*liftCirclePotential W x) := rfl
  have hVnewper : Function.Periodic (Vnew : ℝ → ℝ) T := by
    rw [hVnewLift]
    exact liftCirclePotential_periodic Fnew
  have hVnewclose : ‖Vnew-V‖ < epsilon/4 := by
    have heq : Vnew-V=s • liftCirclePotential W := by dsimp only [Vnew]; abel
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hs,norm_liftCirclePotential]
    have hp : s*‖W‖ < s := by simpa only [mul_one] using mul_lt_mul_of_pos_left hWnorm hs
    exact hp.trans hsepsilon
  have hpert : periodicSchrodinger T Fnew=realPerturbedOperator A B s :=
    periodicSchrodinger_add_real_smul F W s
  have he1spec : e1∈periodicSchrodingerSpectrum T Fnew := by
    change e1∈(periodicSchrodinger T Fnew).realSpectrum
    rw [hpert]
    exact he1
  have he2spec : e2∈periodicSchrodingerSpectrum T Fnew := by
    change e2∈(periodicSchrodinger T Fnew).realSpectrum
    rw [hpert]
    exact he2
  have hedge1 : discriminant Vnew T e1=2 := by
    have hh := (periodicSchrodingerSpectrum_iff_trace_two Fnew e1).mp he1spec
    change discriminant (fun x : ℝ => Fnew x) T e1=2 at hh
    rwa [hVnewfun] at hh
  have hedge2 : discriminant Vnew T e2=2 := by
    have hh := (periodicSchrodingerSpectrum_iff_trace_two Fnew e2).mp he2spec
    change discriminant (fun x : ℝ => Fnew x) T e2=2 at hh
    rwa [hVnewfun] at hh
  have hinwindow {x : ℝ} (hx : x∈Ioo e1 e2) : |x-energy| < r := by
    apply abs_lt.mpr
    constructor <;> linarith [(abs_lt.mp hnear1).1,(abs_lt.mp hnear2).2,hx.1,hx.2]
  have hno : ∀ x∈Ioo e1 e2, discriminant Vnew T x≠2 := by
    intro x hx hxe
    have hspec : x∈periodicSchrodingerSpectrum T Fnew := by
      apply (periodicSchrodingerSpectrum_iff_trace_two Fnew x).mpr
      change discriminant (fun x : ℝ => Fnew x) T x=2
      rwa [hVnewfun]
    have hspec' : x∈(realPerturbedOperator A B s).realSpectrum := by
      rw [← hpert]
      exact hspec
    rcases hexhaust x hspec' (hinwindow hx).le with h | h <;> linarith [hx.1,hx.2]
  have hlower : ∀ x∈Ioo e1 e2, -2 < discriminant Vnew T x := by
    intro x hx
    have hxr : |x-energy| < delta := lt_of_lt_of_le (hinwindow hx) (by linarith : r ≤ delta)
    have hh := hrectangle s x (by rw [abs_of_pos hs]; exact hsdelta) hxr
    change -2 < discriminant (fun y => V y+s*liftCirclePotential W y) T x at hh
    rw [hVnewExplicit]
    exact hh
  have hgap := discriminant_gt_two_between_equal_edges Vnew.continuous hT hVnewper he12
    hedge1 hedge2 hno hlower
  let midpoint := (e1+e2)/2
  have hmid : midpoint∈Ioo e1 e2 := by dsimp [midpoint]; constructor <;> linarith
  have hmidnear : |midpoint-energy| < r := hinwindow hmid
  let U := energyShiftPotential Vnew midpoint energy
  have hUp := energyShiftPotential_periodic Vnew hVnewper midpoint energy
  have hUclose : ‖U-V‖ < epsilon := by
    calc
      _ = ‖(U-Vnew)+(Vnew-V)‖ := by congr 1; abel
      _ ≤ ‖U-Vnew‖+‖Vnew-V‖ := norm_add_le _ _
      _ < epsilon := by rw [energyShiftPotential_norm_sub,Real.dist_eq]; linarith
  refine ⟨U,hUp,hUclose,?_⟩
  have hfund := realFundamental_energyShiftPotential Vnew midpoint energy hT.le
  have hdisc : discriminant U T energy=discriminant Vnew T midpoint :=
    congrArg (fun A => A 0 0+A 1 1) hfund
  apply hyperbolic_energy_not_mem_spectrum U hT hUp
  change 2 < |discriminant U T energy|
  rw [hdisc]
  exact (hgap midpoint hmid).trans_le (le_abs_self _)

theorem exists_small_superperiod_resolvent_perturbation (V : ℝ →ᵇ ℝ) {T energy epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, 0 < N ∧ ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖U-V‖ < epsilon ∧
      energy∉schrodingerSpectrum U := by
  have hhalf : 0 < epsilon/2 := by positivity
  obtain ⟨N,hN,W,hWp,hWclose,hcases⟩ :=
    exists_resolvent_or_superperiod_identity V (E := energy) hT hper hhalf
  rcases hcases with hnot | hmon
  · exact ⟨N,hN,W,hWp,hWclose.trans (by linarith),hnot⟩
  · have hNT : 0 < (N:ℝ)*T := mul_pos (by exact_mod_cast hN) hT
    obtain ⟨U,hUp,hUclose,hUnot⟩ :=
      exists_small_resolvent_perturbation_at_identity W hNT hWp hhalf hmon
    refine ⟨N,hN,U,hUp,?_,hUnot⟩
    calc
      ‖U-V‖ = ‖(U-W)+(W-V)‖ := by congr 1; abel
      _ ≤ ‖U-W‖+‖W-V‖ := norm_add_le _ _
      _ < epsilon := by linarith

#print axioms exists_small_resolvent_perturbation_at_identity
#print axioms exists_small_superperiod_resolvent_perturbation

end Cantor.ThinSpectrum
