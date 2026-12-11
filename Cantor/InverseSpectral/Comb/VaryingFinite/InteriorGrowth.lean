module

public import Cantor.InverseSpectral.Comb.VaryingFinite.ActualLimit

/-! # A genuine escaping interior sequence for the constructed spectral limit -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Bornology Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def spectralEscapeRoot (n : ℕ) : ℂ := (((n:ℝ)+1):ℂ)+I
def spectralEscapePoint (n : ℕ) : ℂ := (spectralEscapeRoot n)^2

theorem spectralEscapePoint_mem (n : ℕ) : spectralEscapePoint n ∈ upperHalfPlaneSet := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  change 0 < (spectralEscapePoint n).im
  simp only [spectralEscapePoint,spectralEscapeRoot,pow_two,Complex.mul_im,
    Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,Complex.add_im,
    Complex.ofReal_im,Complex.I_im,Complex.one_re,Complex.one_im,zero_add,mul_one,one_mul]
  linarith

theorem spectralPullback_interior_escape {F : ℂ → ℂ} {G : ℝ}
    (hbound : ∀ w ∈ upperHalfPlaneSet, ‖F w-w‖ ≤ G/(2*w.im)) :
    Tendsto (fun n => (F ∘ spectralPrincipalRoot) (spectralEscapePoint n)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_ge_atTop (b+G/2)] with n hn
  have hwr : 0 < (spectralEscapeRoot n).re := by simp [spectralEscapeRoot]; positivity
  have hwi : (spectralEscapeRoot n).im = 1 := by simp [spectralEscapeRoot]
  have hv : (F ∘ spectralPrincipalRoot) (spectralEscapePoint n) = F (spectralEscapeRoot n) := by
    rw [Function.comp_apply,spectralEscapePoint,spectralPrincipalRoot_sq_of_re_pos hwr]
  rw [hv]
  have he := hbound (spectralEscapeRoot n) (show 0 < (spectralEscapeRoot n).im from by rw [hwi]; norm_num)
  rw [hwi,mul_one] at he
  have ht := norm_add_le (F (spectralEscapeRoot n)) (spectralEscapeRoot n-F (spectralEscapeRoot n))
  have heq : F (spectralEscapeRoot n)+(spectralEscapeRoot n-F (spectralEscapeRoot n)) = spectralEscapeRoot n := by ring
  rw [heq,norm_sub_rev] at ht
  have hre := Complex.re_le_norm (spectralEscapeRoot n)
  simp only [spectralEscapeRoot,Complex.add_re,Complex.ofReal_re,Complex.I_re,Complex.one_re,add_zero] at hre
  change (n:ℝ)+1 ≤ ‖spectralEscapeRoot n‖ at hre
  linarith

theorem spectralEscapePoint_cobounded :
    Tendsto spectralEscapePoint atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_ge_atTop (max b 1)] with n hn
  have hn1 : 1 ≤ (n:ℝ) := (le_max_right b 1).trans hn
  have hnb : b ≤ (n:ℝ) := (le_max_left b 1).trans hn
  have hre := Complex.re_le_norm (spectralEscapeRoot n)
  simp only [spectralEscapeRoot,Complex.add_re,Complex.ofReal_re,Complex.I_re,Complex.one_re,add_zero] at hre
  change (n:ℝ)+1 ≤ ‖spectralEscapeRoot n‖ at hre
  change b ≤ ‖(spectralEscapeRoot n)^2‖
  rw [norm_pow]
  nlinarith [norm_nonneg (spectralEscapeRoot n)]

#print axioms spectralEscapePoint_mem
#print axioms spectralPullback_interior_escape
#print axioms spectralEscapePoint_cobounded

end Cantor.InverseSpectral.Comb
