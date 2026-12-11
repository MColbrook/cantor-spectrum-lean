module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletInfinity
public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletUniqueness
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Actual bounded harmonic extensions of arbitrary continuous compact data

Tietze's range-preserving extension and a genuine smooth cutoff produce
the nonnegative compactly supported planar datum required by the checked
Dirichlet exhaustion. Subtracting its constant shift constructs arbitrary
signed boundary data, with their actual range and actual limit at infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem exists_actual_range_preserving_compact_dirichlet
    (f : C(compactSpectrum E,ℝ)) {a b : ℝ} (hab : a≤b)
    (hf : ∀x,f x∈Icc a b) :
    ∃H : ℂ→ℝ,Continuous H ∧ (∀z,H z∈Icc a b) ∧
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀x : compactSpectrum E,H (x.val:ℂ)=f x) ∧
      ∃L : ℝ,Tendsto H (cobounded ℂ) (𝓝 L) := by
  obtain ⟨g,hg,hgf⟩ := f.exists_restrict_eq_forall_mem_of_closed hf (nonempty_Icc.mpr hab)
    (isClosed_compactSpectrum hE hmin)
  let chi : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  let q : ℂ→ℝ := fun z => chi z*(g z.re-a)
  have hqc : Continuous q := (chi.contDiff (n:=0)).continuous.mul
    ((g.continuous.comp Complex.continuous_re).sub continuous_const)
  have hqout (z : ℂ) (hz : 2≤‖z‖) : q z=0 := by
    have hchi : chi z=0 := chi.zero_of_le_dist (by simpa only [dist_zero_right] using! hz)
    simp only [q,hchi,zero_mul]
  have hq0 (z : ℂ) : 0≤q z := mul_nonneg chi.nonneg (sub_nonneg.mpr (hg z.re).1)
  have hqbound (z : ℂ) : q z≤b-a := by
    have hchi : chi z≤1 := chi.le_one
    have hg0 : 0≤g z.re-a := sub_nonneg.mpr (hg z.re).1
    have hgb : g z.re-a≤b-a := sub_le_sub_right (hg z.re).2 a
    calc
      q z≤1*(g z.re-a) := mul_le_mul_of_nonneg_right hchi hg0
      _≤b-a := by simpa only [one_mul] using! hgb
  obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
    exists_actual_bounded_compactDirichlet_extension enum D labels ha hb hE hmin hU hk hk1 hden
      hqc hqout hq0 hqbound
  refine ⟨fun z => H z+a,hHc.add continuous_const,?_,hHh.add (harmonicOnNhd_const a),?_,L+a,?_⟩
  · intro z
    have hz := hHb z
    constructor <;> dsimp only <;> linarith
  · intro x
    have hx : (x.val:ℂ)∈realCarrier (compactSpectrum E) := ⟨by simp,by simpa using! x.property⟩
    have hnorm : (x.val:ℂ)∈closedBall (0:ℂ) 1 := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (compactSpectrum_subset_unit_interval hmin x.property).1]
      exact (compactSpectrum_subset_unit_interval hmin x.property).2
    have hchi : chi (x.val:ℂ)=1 := chi.one_of_mem_closedBall hnorm
    have hgfx : g x.val=f x := congrArg (fun h : C(compactSpectrum E,ℝ) => h x) hgf
    change H (x.val:ℂ)+a=f x
    rw [htrace hx]
    simp only [q,hchi,one_mul,Complex.ofReal_re,hgfx,sub_add_cancel]
  · exact hL.add_const a

theorem exists_actual_norm_bounded_compact_dirichlet [CompactSpace (compactSpectrum E)]
    (f : C(compactSpectrum E,ℝ)) :
    ∃H : ℂ→ℝ,Continuous H ∧ (∀z,|H z|≤‖f‖) ∧
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀x : compactSpectrum E,H (x.val:ℂ)=f x) ∧
      ∃L : ℝ,Tendsto H (cobounded ℂ) (𝓝 L) := by
  obtain ⟨H,hHc,hHb,hHh,htrace,hlim⟩ :=
    exists_actual_range_preserving_compact_dirichlet enum D labels ha hb hE hmin hU hk hk1 hden f
      (neg_le_self (norm_nonneg f)) (fun x => ⟨f.neg_norm_le_apply x,f.apply_le_norm x⟩)
  exact ⟨H,hHc,fun z => abs_le.mpr (hHb z),hHh,htrace,hlim⟩

theorem exists_actual_nonnegative_compact_dirichlet [CompactSpace (compactSpectrum E)]
    (f : C(compactSpectrum E,ℝ)) (hf : 0≤f) :
    ∃H : ℂ→ℝ,Continuous H ∧ (∀z,0≤H z ∧ H z≤‖f‖) ∧
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀x : compactSpectrum E,H (x.val:ℂ)=f x) ∧
      ∃L : ℝ,Tendsto H (cobounded ℂ) (𝓝 L) := by
  exact exists_actual_range_preserving_compact_dirichlet enum D labels ha hb hE hmin hU hk hk1 hden f
    (norm_nonneg f) (fun x => ⟨hf x,f.apply_le_norm x⟩)

#print axioms exists_actual_range_preserving_compact_dirichlet
#print axioms exists_actual_norm_bounded_compact_dirichlet
#print axioms exists_actual_nonnegative_compact_dirichlet

end Cantor.InverseSpectral.DirectCauchy
