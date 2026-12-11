module

public import Cantor.InverseSpectral.Realization.FiniteBandEdges
public import Mathlib.Order.Fin.Basic

/-! # Constructed positive, strictly ordered finite slit bases -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteBoundary_inter_band_increment {i j : Fin N} (hij : i.val+1=j.val) :
    ∃r : ℝ, 0<r ∧ D.finiteQuasimomentumBoundary (D.left j)=
      D.finiteQuasimomentumBoundary (D.left i)+(r : ℂ) := by
  obtain ⟨r,hr,heq⟩ := D.inter_band_increment hij
  rw [D.quasimomentumBoundary_gap_endpoints] at heq
  refine ⟨r,hr,?_⟩
  dsimp only [finiteQuasimomentumBoundary]
  rw [heq]
  ring

theorem finiteBoundary_left_positive (j : Fin N) :
    ∃r : ℝ, 0<r ∧ D.finiteQuasimomentumBoundary (D.left j)=(r : ℂ) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    refine Fin.induction ?_ ?_ j
    · obtain ⟨r,hr,heq⟩ := D.initial_band_increment
      refine ⟨r,hr,?_⟩
      dsimp only [finiteQuasimomentumBoundary]
      rw [heq]
      ring
    · intro i hi
      obtain ⟨r,hr,heq⟩ := hi
      obtain ⟨s,hs,hstep⟩ := D.finiteBoundary_inter_band_increment
        (i := i.castSucc) (j := i.succ) rfl
      refine ⟨r+s,add_pos hr hs,?_⟩
      rw [hstep,heq,Complex.ofReal_add]

def finiteSlitBase (j : Fin N) : ℝ :=
  (D.finiteQuasimomentumBoundary (D.left j)).re

theorem finiteBoundary_left (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.left j)=(D.finiteSlitBase j : ℂ) := by
  obtain ⟨r,_,heq⟩ := D.finiteBoundary_left_positive j
  simp [finiteSlitBase,heq]

theorem finiteBoundary_right (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.right j)=(D.finiteSlitBase j : ℂ) := by
  rw [D.finiteQuasimomentumBoundary_gap_endpoints,D.finiteBoundary_left]

theorem finiteSlitBase_pos (j : Fin N) : 0<D.finiteSlitBase j := by
  obtain ⟨r,hr,heq⟩ := D.finiteBoundary_left_positive j
  simpa [finiteSlitBase,heq] using hr

theorem finiteSlitBase_strictMono : StrictMono D.finiteSlitBase := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    obtain ⟨r,hr,heq⟩ := D.finiteBoundary_inter_band_increment
      (i := i.castSucc) (j := i.succ) rfl
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re,Complex.ofReal_re] at hre
    change (D.finiteQuasimomentumBoundary (D.left i.castSucc)).re<
      (D.finiteQuasimomentumBoundary (D.left i.succ)).re
    linarith

theorem finiteBoundary_critical (j : Fin N) :
    D.finiteQuasimomentumBoundary (D.criticalRoot j)=
      (D.finiteSlitBase j : ℂ)+(D.finiteSlitHeight j : ℂ)*I := by
  rw [D.finiteQuasimomentumBoundary_critical,D.finiteBoundary_left]

#print axioms finiteBoundary_inter_band_increment
#print axioms finiteBoundary_left_positive
#print axioms finiteBoundary_left
#print axioms finiteBoundary_right
#print axioms finiteSlitBase_pos
#print axioms finiteSlitBase_strictMono
#print axioms finiteBoundary_critical

end Cantor.InverseSpectral.Realization.FiniteGapData
