module

public import Cantor.InverseSpectral.Realization.Boundary.OriginalBoundaryMap
public import Cantor.InverseSpectral.Realization.Boundary.MartinMonotonicity

/-! # Actual finite spectral and Denjoy exhaustion of the original set

Original labels identify each genuine finite spectrum with the literal
finite prefix of original complementary gaps. The spectra decrease, the
actual Martin functions increase, and every original Denjoy point has an
actual ball on which all sufficiently late finite Martin functions are
harmonic. No spectral-domain exhaustion is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly InnerProductSpace Metric
open scoped Topology

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)

include ha hb

theorem mem_labeled_prefix_finiteBands_iff (n : ℕ) (x : ℝ) :
    x∈(D n).finiteBands ↔ 0≤x ∧ ∀j : ℕ, j<n → x∉(enum j).carrier := by
  constructor
  · intro hx
    refine ⟨hx.1,fun j hj hgap => ?_⟩
    apply hx.2 (mem_iUnion.mpr ⟨labels n ⟨j,hj⟩,?_⟩)
    simpa only [ha,hb] using hgap
  · rintro ⟨hx0,hx⟩
    refine ⟨hx0,?_⟩
    intro hgap
    obtain ⟨i,hi⟩ := mem_iUnion.mp hgap
    let j : Fin n := (labels n).symm i
    have hl : (D n).left i=(enum j.val).left := by simpa only [j,Equiv.apply_symm_apply] using ha n j
    have hr : (D n).right i=(enum j.val).right := by simpa only [j,Equiv.apply_symm_apply] using hb n j
    exact hx j.val j.isLt (by simpa only [hl,hr] using hi)

theorem antitone_labeled_prefix_finiteBands : Antitone (fun n => (D n).finiteBands) := by
  intro n m hnm x hx
  rw [mem_labeled_prefix_finiteBands_iff enum D labels ha hb] at hx ⊢
  exact ⟨hx.1,fun j hj => hx.2 j (hj.trans_le hnm)⟩

theorem monotone_labeled_prefix_finiteMartin (z : ℂ) : Monotone (fun n => (D n).finiteMartin z) := by
  intro n m hnm
  exact finiteMartin_le_of_spectrum_subset (D n) (D m)
    (antitone_labeled_prefix_finiteBands enum D labels ha hb hnm) z

theorem eventually_harmonic_labeled_prefix_finiteMartin
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) :
    ∀z∈(realCarrier E)ᶜ, ∃r>0, ball z r⊆(realCarrier E)ᶜ ∧
      ∃n0 : ℕ, ∀n, HarmonicOnNhd (D (n+n0)).finiteMartin (ball z r) := by
  intro z hz
  have hsome : ∃n0 : ℕ, z∈(realCarrier (D n0).finiteBands)ᶜ := by
    by_cases hzim : z.im=0
    · have hnotE : z.re∉E := fun hx => hz ⟨hzim,hx⟩
      by_cases hx0 : 0≤z.re
      · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx0 hnotE
        let j : ℕ := enum.symm g
        refine ⟨j+1,fun hzin => ?_⟩
        have hprefix := (mem_labeled_prefix_finiteBands_iff enum D labels ha hb (j+1) z.re).mp hzin.2
        apply hprefix.2 j (Nat.lt_succ_self j)
        simpa only [j,Equiv.apply_symm_apply] using hg
      · exact ⟨0,fun hzin => hx0 hzin.2.1⟩
    · exact ⟨0,fun hzin => hzim hzin.1⟩
  obtain ⟨n0,hz0⟩ := hsome
  have hopen : IsOpen (realCarrier (D n0).finiteBands)ᶜ :=
    (isClosed_realCarrier (D n0).isClosed_finiteBands).isOpen_compl
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen z hz0
  have hanti := antitone_labeled_prefix_finiteBands enum D labels ha hb
  refine ⟨r,hr,?_,n0,fun n => ?_⟩
  · intro w hw hwin
    exact (hball hw) ⟨hwin.1,labeled_prefix_bands_contains_original hmin enum D labels ha hb n0 hwin.2⟩
  · apply (D (n+n0)).harmonicOnNhd_finiteMartin.mono
    intro w hw hwin
    exact (hball hw) ⟨hwin.1,hanti (Nat.le_add_left n0 n) hwin.2⟩

#print axioms mem_labeled_prefix_finiteBands_iff
#print axioms antitone_labeled_prefix_finiteBands
#print axioms monotone_labeled_prefix_finiteMartin
#print axioms eventually_harmonic_labeled_prefix_finiteMartin

end Cantor.InverseSpectral.Realization.Boundary
