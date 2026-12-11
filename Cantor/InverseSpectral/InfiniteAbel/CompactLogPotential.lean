module

public import Cantor.InverseSpectral.InfiniteAbel.CompactLogInfinity
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureInfinity

/-! # The actual harmonic measure represents the compact Green potential

This first proves the literal logarithmic-potential identity on the
negative real axis. The actual bounded log-data Dirichlet solution has
the required carrier trace and its proved infinity value. The genuine
harmonic measure evaluation theorem therefore supplies the identity;
no Riesz/log-potential identification is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def compactLogPotential (K : Set ℝ) (mu : Measure K) (z : ℂ) : ℝ :=
  ∫t : K,Real.log ‖z-(t.val : ℂ)‖ ∂mu

def compactLogDatum {E : Set ℝ} (hmin : IsLeast E 0) (x : ℝ) (hx : x<0) : C(compactSpectrum E,ℝ) :=
  ⟨fun t=>Real.log (t.val-x),(continuous_subtype_val.sub continuous_const).log (fun t=>by
    have ht0 := (compactSpectrum_subset_unit_interval hmin t.property).1
    exact ne_of_gt (by linarith : 0<t.val-x))⟩

theorem compactLogDatum_eq_norm {E : Set ℝ} (hmin : IsLeast E 0) {x : ℝ} (hx : x<0)
    (t : compactSpectrum E) : compactLogDatum hmin x hx t=Real.log ‖(t.val : ℂ)-(x : ℂ)‖ := by
  have ht0 := (compactSpectrum_subset_unit_interval hmin t.property).1
  rw [← ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0≤t.val-x)]
  rfl

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

def actualLogDirichletWitness {x : ℝ} (hx : x<0) :
    BoundedDirichletInfinityWitness (compactSpectrum E) (compactLogDatum hmin x hx) where
  extension := compactLogDirichlet D x
  continuous := continuous_compactLogDirichlet enum D labels ha hb hE hmin hU hk hk1 hden hx
  bounded := exists_bound_compactLogDirichlet enum D labels ha hb hE hmin hU hk hk1 hden hx
  harmonic := harmonicOnNhd_compactLogDirichlet enum D labels ha hb hE hmin hU hk hk1 hden hx
  trace t := (compactLogDirichlet_trace enum D labels ha hb hE hmin hU hk hk1 hden hx
    (w := (t.val : ℂ)) ⟨by simp,t.property⟩).trans (compactLogDatum_eq_norm hmin hx t).symm
  value := originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1)
  limit := tendsto_compactLogDirichlet_cobounded enum D labels ha hb hE hmin hU hk hk1 hden hx

theorem compactLogPotential_eq_originalGreen_negative {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) {x : ℝ} (hx : x<0) :
    compactLogPotential (compactSpectrum E) mu (x : ℂ)=
      originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1) := by
  have heval := hmu.2.2 (compactLogDatum hmin x hx)
    (actualLogDirichletWitness enum D labels ha hb hE hmin hU hk hk1 hden hx)
  calc
    _ = ∫t : compactSpectrum E,compactLogDatum hmin x hx t ∂mu := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun t=>by
        rw [compactLogDatum_eq_norm hmin hx t,norm_sub_rev])
    _ = _ := heval

theorem exists_actual_original_green_logpotential_negative :
    ∃mu : Measure (compactSpectrum E),IsHarmonicMeasureAtInfinity (compactSpectrum E) mu ∧
      ∀x : ℝ,x<0 → compactLogPotential (compactSpectrum E) mu (x : ℂ)=
        originalKelvinGreen D (x : ℂ)-originalGreenRegularPart D (-1) (-1) := by
  obtain ⟨mu,hmu⟩ := exists_actual_original_compact_harmonic_measure enum D labels ha hb hE hmin hU hk hk1 hden
  exact ⟨mu,hmu,fun x hx=>compactLogPotential_eq_originalGreen_negative enum D labels ha hb hE hmin hU hk hk1 hden hmu hx⟩

#print axioms compactLogDatum_eq_norm
#print axioms actualLogDirichletWitness
#print axioms compactLogPotential_eq_originalGreen_negative
#print axioms exists_actual_original_green_logpotential_negative

end Cantor.InverseSpectral.InfiniteAbel
