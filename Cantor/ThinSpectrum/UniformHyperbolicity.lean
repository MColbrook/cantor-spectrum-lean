module

public import Cantor.ThinSpectrum.TransferPowerGrowth
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

/-!
# Finite uniform hyperbolic transfer covers

This proves the compactness step from pointwise hyperbolicity to finitely many
actual transfer matrices with one positive exponential growth rate throughout
a compact parameter set. No continuity of an abstract spectral radius is assumed.
The finite maximum of the absolute traces is an ordinary continuous real
function, so its compact minimum lies strictly above two.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set

theorem exists_finite_uniform_trace_cover {X I : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (A : I → X → Matrix2)
    (hcont : ∀ i, Continuous (fun x => (A i x) 0 0+(A i x) 1 1))
    (hpoint : ∀ x ∈ K, ∃ i, 2 < |(A i x) 0 0+(A i x) 1 1|) :
    ∃ F : Finset I, ∃ eta : ℝ, 2 < eta ∧
      ∀ x ∈ K, ∃ i ∈ F, eta ≤ |(A i x) 0 0+(A i x) 1 1| := by
  classical
  let U : I → Set X := fun i => {x | 2 < |(A i x) 0 0+(A i x) 1 1|}
  have hUopen : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const (hcont i).abs
  have hUcover : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := hpoint x hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨F,hFcover⟩ := hK.elim_finite_subcover U hUopen hUcover
  have hFne : F.Nonempty := by
    obtain ⟨x,hx⟩ := hKne
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hFcover hx)
    exact ⟨i,hi⟩
  let g : X → ℝ := fun x => F.sup' hFne (fun i => |(A i x) 0 0+(A i x) 1 1|)
  have hgcont : Continuous g :=
    Continuous.finset_sup'_apply hFne (fun i _ => (hcont i).abs)
  have hglarge : ∀ x ∈ K, 2 < g x := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hFcover hx)
    exact lt_of_lt_of_le hxi (Finset.le_sup' (fun i => |(A i x) 0 0+(A i x) 1 1|) hi)
  obtain ⟨eta,heta,hbound⟩ := hK.exists_forall_le' hgcont.continuousOn hglarge
  refine ⟨F,eta,heta,?_⟩
  intro x hx
  obtain ⟨i,hi,hieq⟩ := F.exists_mem_eq_sup' hFne
    (fun i => |(A i x) 0 0+(A i x) 1 1|)
  refine ⟨i,hi,?_⟩
  simpa only [g,hieq] using hbound x hx

/-- A compact family covered pointwise by hyperbolic determinant-one matrices
has a finite cover with one strictly positive exponential power-growth rate. -/
theorem exists_finite_uniform_transfer_growth {X I : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (A : I → X → Matrix2)
    (hcont : ∀ i, Continuous (fun x => (A i x) 0 0+(A i x) 1 1))
    (hdet : ∀ i, ∀ x ∈ K, (A i x).det=1)
    (hpoint : ∀ x ∈ K, ∃ i, 2 < |(A i x) 0 0+(A i x) 1 1|) :
    ∃ F : Finset I, ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ K, ∃ i ∈ F, ∀ n : ℕ, Real.exp ((n:ℝ)*c) ≤ hsNorm ((A i x)^n) := by
  obtain ⟨F,eta,heta,hcover⟩ := exists_finite_uniform_trace_cover hK hKne A hcont hpoint
  refine ⟨F,Real.log (eta/2),Real.log_pos (by linarith),?_⟩
  intro x hx
  obtain ⟨i,hi,htrace⟩ := hcover x hx
  exact ⟨i,hi,fun n => transfer_power_growth_of_trace_lower (hdet i x hx) heta htrace n⟩

#print axioms exists_finite_uniform_trace_cover
#print axioms exists_finite_uniform_transfer_growth

end Cantor.ThinSpectrum
