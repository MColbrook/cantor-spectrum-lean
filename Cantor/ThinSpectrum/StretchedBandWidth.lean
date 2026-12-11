module

public import Cantor.ThinSpectrum.PeriodicBandWidth
public import Cantor.ThinSpectrum.ExponentialAbsorption

/-!
# The exact manuscript scale for actual long-block approximants

The integer-multiple periods tend to infinity. Exponential widths in the block
count are absorbed into exp(-sqrt(period)), with no rounding of that exponent.
The stated approximation theorem still explicitly takes the genuine finite
resolvent cover as input; gap opening supplies that input separately.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Filter Set Cantor.Operators IDS
open scoped Topology BoundedContinuousFunction

theorem blockPeriod_eq_linear (ell n : ℕ) (T : ℝ) :
    blockPeriod ell n T=(n:ℝ)*((ell:ℝ)*T)+2*((ell:ℝ)*T) := by
  dsimp [blockPeriod,blockWidth]
  ring

theorem blockPeriod_tendsto_atTop {ell : ℕ} (hell : 0 < ell) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => blockPeriod ell n T) atTop atTop := by
  have ha : 0 < (ell:ℝ)*T := mul_pos (by exact_mod_cast hell) hT
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono _ (hnat.atTop_mul_const ha)
  intro n
  rw [blockPeriod_eq_linear]
  linarith

theorem eventually_block_exp_lt_exp_neg_sqrt (C : ℝ) {ell : ℕ} (hell : 0 < ell)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      C*Real.exp (-(n:ℝ)*c) < Real.exp (-Real.sqrt (blockPeriod ell n T)) := by
  let a := (ell:ℝ)*T
  let d := c/a
  have ha : 0 < a := mul_pos (by exact_mod_cast hell) hT
  have hd : 0 < d := div_pos hc ha
  have he := eventually_polynomial_exp_lt_exp_neg_sqrt_sequence (C*Real.exp (2*c)) 0 hd
    (blockPeriod_tendsto_atTop hell hT)
  filter_upwards [he] with n hn
  simp only [Real.rpow_zero,mul_one] at hn
  have hexponent : 2*c+-d*blockPeriod ell n T=-(n:ℝ)*c := by
    rw [blockPeriod_eq_linear]
    dsimp [d,a]
    field_simp
    ring
  have heq : (C*Real.exp (2*c))*Real.exp (-d*blockPeriod ell n T)=C*Real.exp (-(n:ℝ)*c) := by
    rw [mul_assoc,← Real.exp_add,hexponent]
  rwa [heq] at hn

theorem exists_large_narrow_periodic_approximation (V : ℝ →ᵇ ℝ) {ell : ℕ} (hell : 0 < ell)
    (W : Fin ell → ℝ →ᵇ ℝ) {T epsilon R : ℝ} (hT : 0 < T)
    (hepsilon : 0 < epsilon) (hR : 0 ≤ R)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hWper : ∀ j, Function.Periodic (W j : ℝ → ℝ) T)
    (hclose : ∀ j, ‖W j-V‖ < epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) (A : ℝ) :
    ∃ n : ℕ, A ≤ blockPeriod ell n T ∧ ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) (blockPeriod ell n T) ∧ ‖U-V‖ < epsilon ∧
      (∀ x, |U x| ≤ ‖V‖+epsilon) ∧
      ∀ a b : ℝ, a<b → Ioo a b⊆Icc (-R) R →
        (∀ E∈Ioo a b, |discriminant U (blockPeriod ell n T) E|<2) →
        b-a < Real.exp (-Real.sqrt (blockPeriod ell n T)) := by
  obtain ⟨c,hc,hconcat⟩ := exists_exponentially_narrow_concatenations V hell W hT
    hepsilon hR hper hWper hclose hcover
  obtain ⟨n,hsmall,hlarge⟩ := ((eventually_block_exp_lt_exp_neg_sqrt
    (2*Real.pi*(1+R+(‖V‖+epsilon))/T) hell hT hc).and
    ((blockPeriod_tendsto_atTop hell hT).eventually (eventually_ge_atTop A))).exists
  obtain ⟨U,hUp,hUn,hUb,hWidth⟩ := hconcat n
  exact ⟨n,hlarge,U,hUp,hUn,hUb,fun a b hab hwindow helliptic =>
    (hWidth a b hab hwindow helliptic).trans_lt hsmall⟩

#print axioms blockPeriod_tendsto_atTop
#print axioms eventually_block_exp_lt_exp_neg_sqrt
#print axioms exists_large_narrow_periodic_approximation

end Cantor.ThinSpectrum
