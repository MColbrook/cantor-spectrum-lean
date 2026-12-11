module

public import Cantor.Operators.ClassicalMaximalDomain
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Identifying an actual nonreal Green solution with the canonical resolvent

The canonical convention is R(z) = (z-A)⁻¹. Consequently a genuine graph
solution of (A-z)u=k is exactly -R(z)k. Self-adjointness supplies the actual
off-real inverse; no extra inverse-interface or Green-kernel assumption is
used. The last theorem connects classical C² solutions with only their value
and second derivative in L² to this actual inverse.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open scoped BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eq_neg_resolvent_of_graph (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) {u k : H}
    (hgraph : (u,z • u+k) ∈ A.graph) : u = -A.resolvent z k := by
  obtain ⟨x,hx,hy⟩ := A.mem_graph_iff.mp hgraph
  have hr := A.resolvent_smul_sub_apply (hA.mem_resolventSet_of_im_ne_zero hz) x
  have hsub : z • u-(z • u+k) = -k := by abel
  rw [hx,hy,hsub,map_neg] at hr
  exact hr.symm

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem schrodinger_eq_neg_resolvent_of_graph (V : E →ᵇ ℝ)
    {z : ℂ} (hz : z.im ≠ 0) {u k : L2Space E}
    (hgraph : (u,z • u+k) ∈ (schrodinger V).graph) :
    u = -(schrodinger V).resolvent z k :=
  eq_neg_resolvent_of_graph (schrodinger V) (schrodinger_isSelfAdjoint E V) hz hgraph

theorem classical_eq_neg_schrodinger_resolvent (V : ℝ →ᵇ ℝ) {f g h : ℝ → ℂ}
    (hdf : ∀ x, HasDerivAt f (g x) x) (hdg : ∀ x, HasDerivAt g (h x) x)
    (hhc : Continuous h) (fL hL kL : L2Space ℝ)
    (hfae : fL =ᵐ[MeasureTheory.volume] f) (hhae : hL =ᵐ[MeasureTheory.volume] h)
    {z : ℂ} (hz : z.im ≠ 0)
    (heq : -hL+potentialOp V fL = z • fL+kL) :
    fL = -(schrodinger V).resolvent z kL := by
  obtain ⟨hf,hact⟩ := classical_schrodinger_graph_of_L2_second V
    hdf hdg hhc fL hL hfae hhae
  apply schrodinger_eq_neg_resolvent_of_graph ℝ V hz
  exact (schrodinger V).mem_graph_iff.mpr ⟨⟨fL,hf⟩,rfl,hact.trans heq⟩

end Cantor.Operators

#print axioms Cantor.Operators.eq_neg_resolvent_of_graph
#print axioms Cantor.Operators.schrodinger_eq_neg_resolvent_of_graph
#print axioms Cantor.Operators.classical_eq_neg_schrodinger_resolvent
