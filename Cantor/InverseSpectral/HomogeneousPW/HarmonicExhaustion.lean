module

public import TauCeti.Analysis.PDE.Harnack.Convergence

/-! # Harmonic limits for genuine exhausting domains

The functions need only be harmonic on each small ball after finitely
many terms. This applies to clipped Perron or Green exhaustions, without
asserting harmonicity of their zero extensions across the outer circles.
The analytic convergence input is the canonical Harnack convergence theorem.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set Metric Filter InnerProductSpace TauCeti
open scoped Topology

theorem ciSup_nat_add_eq_of_monotone {f : ℕ→ℝ} (hf : Monotone f)
    (hb : BddAbove (range f)) (n₀ : ℕ) :
    (⨆ n, f (n+n₀)) = ⨆ n, f n := by
  have hbt : BddAbove (range (fun n=>f (n+n₀))) := by
    obtain ⟨M,hM⟩:=hb
    exact ⟨M,by rintro y ⟨n,rfl⟩; exact hM (mem_range_self _)⟩
  apply le_antisymm
  · exact ciSup_le (fun n=>le_ciSup hb (n+n₀))
  · apply ciSup_le
    intro n
    exact (hf (Nat.le_add_right n n₀)).trans (le_ciSup hbt n)

theorem harmonicOnNhd_ciSup_of_monotone_exhaustion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→E→ℝ} {Ω : Set E}
    (hmono : ∀x∈Ω,Monotone (fun n=>F n x))
    (hbdd : ∀x∈Ω,BddAbove (range (fun n=>F n x)))
    (hlocal : ∀x∈Ω,∃r>0,ball x r⊆Ω ∧
      ∃n₀,∀n,HarmonicOnNhd (F (n+n₀)) (ball x r)) :
    HarmonicOnNhd (fun x=>⨆n,F n x) Ω := by
  intro x hx
  obtain ⟨r,hr,hsub,n₀,hF⟩:=hlocal x hx
  have hbt : BddAbove (range (fun n=>F (n+n₀) x)) := by
    obtain ⟨M,hM⟩:=hbdd x hx
    exact ⟨M,by rintro y ⟨n,rfl⟩; exact hM (mem_range_self _)⟩
  have hh := harmonicOnNhd_iSup_of_monotone isOpen_ball (convex_ball x r).isPreconnected hF
    (fun y hy=>fun i j hij=>(hmono y (hsub hy)) (Nat.add_le_add_right hij n₀))
    (mem_ball_self hr) hbt
  have heq : (fun y=>⨆n,F (n+n₀) y)=ᶠ[𝓝 x](fun y=>⨆n,F n y) := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact ciSup_nat_add_eq_of_monotone (hmono y (hsub hy)) (hbdd y (hsub hy)) n₀
  exact (harmonicAt_congr_nhds heq).1 (hh x (mem_ball_self hr))

#print axioms ciSup_nat_add_eq_of_monotone
#print axioms harmonicOnNhd_ciSup_of_monotone_exhaustion

end Cantor.InverseSpectral.HomogeneousPW
