module

public import Cantor.InverseSpectral.DirectCauchy.DirichletPointFunctional
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # Actual bounded-continuous and reflection interfaces for Dirichlet solutions

The witness's actual bound constructs a genuine bounded continuous
function. Reflection has the same real-carrier trace and actual global
bound; proved bounded Denjoy uniqueness gives symmetry without adding
it as an assumption on the constructed solution.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.BoundedDirichletInfinityWitness

open Bornology Complex Metric Set MeasureTheory TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped ComplexConjugate BoundedContinuousFunction

variable {K : Set ℝ} {f : C(K,ℝ)} (W : BoundedDirichletInfinityWitness K f)

def toBCF : ℂ →ᵇ ℝ :=
  let M := Classical.choose W.bounded
  let hM := Classical.choose_spec W.bounded
  BoundedContinuousFunction.mkOfBound ⟨W.extension,W.continuous⟩ (M+M) (fun x y => by
    calc
      dist (W.extension x) (W.extension y)=‖W.extension x-W.extension y‖ := dist_eq_norm _ _
      _ ≤ ‖W.extension x‖+‖W.extension y‖ := norm_sub_le _ _
      _ ≤ M+M := add_le_add (by simpa only [Real.norm_eq_abs] using hM x)
        (by simpa only [Real.norm_eq_abs] using hM y))

theorem toBCF_apply (z : ℂ) : W.toBCF z=W.extension z := rfl

theorem harmonic_conjugate_reflection :
    HarmonicOnNhd (fun z => W.extension (conj z)) (realCarrier K)ᶜ := by
  intro z hz
  have hcz : conj z ∈ (realCarrier K)ᶜ := by
    intro hc
    apply hz
    exact ⟨by simpa only [Complex.conj_im,neg_eq_zero] using hc.1,by simpa only [Complex.conj_re] using hc.2⟩
  simpa only [Function.comp_def,Complex.conjLIE_apply] using!
    (harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).mpr (W.harmonic (conj z) hcz)

theorem reflection_symmetric (hK : IsClosed K) (hb : IsBounded K) (hm : 0 < volume.real K) (z : ℂ) :
    W.extension (conj z)=W.extension z := by
  obtain ⟨M,hM⟩ := W.bounded
  have heq : W.extension=(fun z => W.extension (conj z)) :=
    bounded_compact_denjoy_extension_unique hK hb hm W.continuous
      (W.continuous.comp Complex.continuous_conj) W.harmonic W.harmonic_conjugate_reflection
      hM (fun w => hM (conj w)) (by
        intro w hw
        have hcw : conj w=w := by apply Complex.ext <;> simp [hw.1]
        change W.extension w=W.extension (conj w)
        rw [hcw])
  exact (congrArg (fun H : ℂ → ℝ => H z) heq).symm

#print axioms toBCF_apply
#print axioms harmonic_conjugate_reflection
#print axioms reflection_symmetric

end Cantor.InverseSpectral.DirectCauchy.BoundedDirichletInfinityWitness
