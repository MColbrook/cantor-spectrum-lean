module

public import Cantor.ThinSpectrum.CutoffGraph
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Explicit scaled smooth cutoffs

A fixed genuine smooth bump, equal to one on [-1,1] and supported in [-2,2],
is rescaled by R. The first two derivatives have the exact R⁻¹ and R⁻² bounds
needed for the Floquet Weyl sequence. The cutoff functions are constructed,
not supplied by a spectral approximation hypothesis.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory
open scoped SchwartzMap

def unitCutoffBump : ContDiffBump (0:ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def baseCutoff : 𝓢(ℝ,ℝ) :=
  unitCutoffBump.hasCompactSupport.toSchwartzMap unitCutoffBump.contDiff

def baseCutoffD : 𝓢(ℝ,ℝ) := SchwartzMap.derivCLM ℝ ℝ baseCutoff
def baseCutoffDD : 𝓢(ℝ,ℝ) := SchwartzMap.derivCLM ℝ ℝ baseCutoffD

def scaledCutoff (R x : ℝ) : ℂ := (baseCutoff (x/R):ℂ)
def scaledCutoffD (R x : ℝ) : ℂ := ((baseCutoffD (x/R)/R:ℝ):ℂ)
def scaledCutoffDD (R x : ℝ) : ℂ := ((baseCutoffDD (x/R)/R^2:ℝ):ℂ)

theorem scaledCutoff_continuous (R : ℝ) : Continuous (scaledCutoff R) :=
  Complex.continuous_ofReal.comp (baseCutoff.continuous.comp (continuous_id.div_const R))

theorem scaledCutoffD_continuous (R : ℝ) : Continuous (scaledCutoffD R) :=
  Complex.continuous_ofReal.comp ((baseCutoffD.continuous.comp (continuous_id.div_const R)).div_const R)

theorem scaledCutoffDD_continuous (R : ℝ) : Continuous (scaledCutoffDD R) :=
  Complex.continuous_ofReal.comp ((baseCutoffDD.continuous.comp (continuous_id.div_const R)).div_const (R^2))

theorem hasDerivAt_scaledCutoff (R x : ℝ) :
    HasDerivAt (scaledCutoff R) (scaledCutoffD R x) x := by
  have h := ((baseCutoff.hasDerivAt (x/R)).comp x ((hasDerivAt_id x).div_const R)).ofReal_comp
  simpa [scaledCutoff,scaledCutoffD,baseCutoffD,div_eq_mul_inv] using! h

theorem hasDerivAt_scaledCutoffD (R x : ℝ) :
    HasDerivAt (scaledCutoffD R) (scaledCutoffDD R x) x := by
  have h := (((baseCutoffD.hasDerivAt (x/R)).comp x
    ((hasDerivAt_id x).div_const R)).div_const R).ofReal_comp
  change HasDerivAt (fun y => ((baseCutoffD (y/R)/R:ℝ):ℂ)) (scaledCutoffDD R x) x
  simpa [scaledCutoffDD,baseCutoffDD,div_eq_mul_inv,pow_two,mul_assoc] using! h

theorem scaledCutoff_one {R x : ℝ} (hR : 0 < R) (hx : x ∈ Icc 0 R) : scaledCutoff R x=1 := by
  have hnonneg : 0 ≤ x/R := div_nonneg hx.1 hR.le
  have habs : |x/R| ≤ 1 := by rw [abs_of_nonneg hnonneg]; exact (div_le_one hR).mpr hx.2
  have hb := unitCutoffBump.one_of_mem_closedBall
    (by simpa [Real.dist_eq,unitCutoffBump,abs_div] using! habs : x/R ∈ Metric.closedBall (0:ℝ) unitCutoffBump.rIn)
  change (unitCutoffBump (x/R):ℂ)=1
  rw [hb]
  rfl

theorem scaledCutoff_support_subset {R : ℝ} (hR : 0 < R) :
    Function.support (scaledCutoff R) ⊆ Icc (-2*R) (2*R) := by
  intro x hx
  have hb : unitCutoffBump (x/R)≠0 := by
    change scaledCutoff R x≠0 at hx
    change (unitCutoffBump (x/R):ℂ)≠0 at hx
    exact Complex.ofReal_ne_zero.mp hx
  have hxball : x/R ∈ Metric.ball (0:ℝ) unitCutoffBump.rOut := by
    rw [← unitCutoffBump.support_eq]
    exact hb
  have hquot : |x|/R < 2 := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_div,abs_of_pos hR,unitCutoffBump] using hxball
  have habsx : |x| < 2*R := (div_lt_iff₀ hR).mp hquot
  exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩

theorem scaledCutoff_tsupport_subset {R : ℝ} (hR : 0 < R) :
    tsupport (scaledCutoff R) ⊆ Icc (-2*R) (2*R) :=
  closure_minimal (scaledCutoff_support_subset hR) isClosed_Icc

theorem scaledCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (scaledCutoff R) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (scaledCutoff_tsupport_subset hR)

theorem scaledCutoffD_zero_of_not_mem {R x : ℝ} (hR : 0 < R)
    (hx : x ∉ Icc (-2*R) (2*R)) : scaledCutoffD R x=0 := by
  have hxs : x ∉ tsupport (scaledCutoff R) := fun h => hx (scaledCutoff_tsupport_subset hR h)
  exact (hasDerivAt_scaledCutoff R x).unique (HasDerivAt.of_notMem_tsupport hxs)

theorem scaledCutoffDD_zero_of_not_mem {R x : ℝ} (hR : 0 < R)
    (hx : x ∉ Icc (-2*R) (2*R)) : scaledCutoffDD R x=0 := by
  have hderiv : scaledCutoffD R=deriv (scaledCutoff R) :=
    funext fun y => (hasDerivAt_scaledCutoff R y).deriv.symm
  have hsub : tsupport (scaledCutoffD R) ⊆ Icc (-2*R) (2*R) := by
    rw [hderiv]
    exact tsupport_deriv_subset.trans (scaledCutoff_tsupport_subset hR)
  exact (hasDerivAt_scaledCutoffD R x).unique
    (HasDerivAt.of_notMem_tsupport (fun h => hx (hsub h)))

theorem exists_scaledCutoff_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : ℝ,
      ‖scaledCutoffD R x‖ ≤ C/R ∧ ‖scaledCutoffDD R x‖ ≤ C/R^2 := by
  have hbasecompact : HasCompactSupport (baseCutoff : ℝ → ℝ) := unitCutoffBump.hasCompactSupport
  have hDcompact : HasCompactSupport (baseCutoffD : ℝ → ℝ) := hbasecompact.deriv
  have hDDcompact : HasCompactSupport (baseCutoffDD : ℝ → ℝ) := hDcompact.deriv
  obtain ⟨C1,hC1⟩ := baseCutoffD.continuous.bounded_above_of_compact_support hDcompact
  obtain ⟨C2,hC2⟩ := baseCutoffDD.continuous.bounded_above_of_compact_support hDDcompact
  let C := max (max C1 C2) 1
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,hC,fun R hR x => ⟨?_,?_⟩⟩
  · simp only [scaledCutoffD,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right ((hC1 (x/R)).trans h1) hR.le
  · simp only [scaledCutoffDD,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hR)]
    exact div_le_div_of_nonneg_right ((hC2 (x/R)).trans h2) (sq_nonneg R)

#print axioms hasDerivAt_scaledCutoff
#print axioms hasDerivAt_scaledCutoffD
#print axioms scaledCutoff_one
#print axioms scaledCutoff_hasCompactSupport
#print axioms exists_scaledCutoff_derivative_bound

end Cantor.ThinSpectrum
