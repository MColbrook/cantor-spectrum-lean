module

public import Cantor.ThinSpectrum.ArbitraryPeriodConcatenation
public import Cantor.ThinSpectrum.ConcatenationGrowth
public import Cantor.ThinSpectrum.PeriodicBandWidth

/-! # Actual exponential band bounds with a prescribed total period

The positive exponential rate depends only on the finite resolvent family.
It applies to every padded total period, not only the special equal-block
sequence. No endpoint phase derivative or spectral surrogate is used.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem exists_prescribed_period_narrow_concatenations (V : ℝ→ᵇℝ) {ell : ℕ} (hell : 0<ell)
    (W : Fin ell→ℝ→ᵇℝ) {T epsilon R : ℝ} (hT : 0<T) (hepsilon : 0<epsilon) (hR : 0≤R)
    (hWper : ∀ j, Function.Periodic (W j:ℝ→ℝ) T) (hclose : ∀ j, ‖W j-V‖<epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (L : ℝ),
      Function.Periodic (V:ℝ→ℝ) L → blockPeriod ell n T≤L →
      ∃ U : ℝ→ᵇℝ, Function.Periodic (U:ℝ→ℝ) L ∧ ‖U-V‖<epsilon ∧
        (∀ x, |U x|≤‖V‖+epsilon) ∧
        ∀ a b : ℝ, a<b → Ioo a b⊆Icc (-R) R →
          (∀ E∈Ioo a b, |discriminant U L E|<2) →
          b-a≤(2*Real.pi*(1+R+(‖V‖+epsilon))/T)*Real.exp (-(n:ℝ)*c) := by
  have hKne : (Icc (-R) R).Nonempty := ⟨0,by constructor <;> linarith⟩
  have hpoint (E : ℝ) (hE : E∈Icc (-R) R) :
      ∃ j, 2 < |(realFundamental (W j) E T) 0 0+(realFundamental (W j) E T) 1 1| := by
    obtain ⟨j,hj⟩ := hcover E hE
    refine ⟨j,lt_of_not_ge (fun h => hj ?_)⟩
    exact (mem_schrodingerSpectrum_iff_abs_trace_le_two (W j) hT (hWper j)).mpr h
  obtain ⟨_F,eta,heta,hecover⟩ := exists_finite_uniform_trace_cover isCompact_Icc hKne
    (fun j E => realFundamental (W j) E T)
    (fun j => continuous_realFundamental_trace (W j).continuous T) hpoint
  let c := Real.log (eta/2)
  have hc : 0<c := Real.log_pos (by linarith)
  refine ⟨c,hc,?_⟩
  intro n L hperL hfits
  obtain ⟨U,hUp,hUn,hUeq⟩ := exists_padded_long_block_concatenation V hell W hT hperL hclose n hfits
  have hL : 0<L := (mul_pos (by exact_mod_cast hell) (blockWidth_pos n hT)).trans_le hfits
  have hUb (x : ℝ) : |U x|≤‖V‖+epsilon := by
    have hn : ‖U‖≤‖U-V‖+‖V‖ := by simpa only [sub_add_cancel] using norm_add_le (U-V) V
    have hx := U.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    linarith
  have hUg (E : ℝ) (hE : E∈Icc (-R) R) (w : ℝ→ℂ)
      (hw : TauCeti.IsHillSolution (fun x => -U x) (E:ℂ) w)
      (hwronskian : 0<(hillSolutionPair hw).wronskian 0) :
      T*Real.exp ((n:ℝ)*c)≤∫ x in 0..L, hsNorm ((hillSolutionPair hw).conjugacy x)^2 := by
    obtain ⟨j,_hj,htrace⟩ := hecover E hE
    apply conjugacy_integral_lower_on_periodic_block U.continuous (W j).continuous hT
      (hWper j) heta htrace n (by simpa only [blockEnd] using hUeq j) _ _ hw hwronskian
    · have hleft := block_layout_left n j.val hT
      linarith
    · have hright := (block_layout_right n hT j).trans hfits
      dsimp only [blockEnd] at hright
      linarith
  let C := 1+R+(‖V‖+epsilon)
  have hC : 0<C := by dsimp [C];positivity
  let A := T*Real.exp ((n:ℝ)*c)/(2*Real.pi*L*C)
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨U,hUp,hUn,hUb,?_⟩
  intro a b hab hwindow helliptic
  have hdensity (E : ℝ) (hE : E∈Ioo a b) : A≤phaseDensity U L E := by
    obtain ⟨w,hw,_hw0,rho,hrho,hfloquet,hWr⟩ :=
      exists_positive_floquet_solution U.continuous hUp (helliptic E hE)
    have hi := hUg E (hwindow hE) w hw hWr
    have hp := phaseDensity_conjugacy_lower U.continuous hw hfloquet hrho hWr hL
      (helliptic E hE) (abs_le.mpr (hwindow hE)) (fun x _ => hUb x)
    exact (div_le_div_of_nonneg_right hi (by positivity : 0≤2*Real.pi*L*C)).trans hp
  have hlength := band_length_le_of_phaseDensity_lower U.continuous hL hab hA helliptic hdensity
  have heq : 1/(L*A)=(2*Real.pi*C/T)*Real.exp (-(n:ℝ)*c) := by
    dsimp only [A]
    rw [show -(n:ℝ)*c= -((n:ℝ)*c) by ring,Real.exp_neg]
    field_simp
  simpa only [heq,C] using hlength

#print axioms exists_prescribed_period_narrow_concatenations

end Cantor.ThinSpectrum
