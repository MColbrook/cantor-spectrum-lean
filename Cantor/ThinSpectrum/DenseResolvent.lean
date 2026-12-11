module

public import Cantor.Operators.Spectrum
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Extending an actual inverse from a dense set by the closed graph

The operator is the genuine partially defined Hilbert-space operator. A
bounded right inverse on a dense set extends by closedness. Symmetry and
surjectivity then give the other inverse identity at real energy.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Cantor.Operators
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isResolventAt_of_dense_right_inverse (A : H →ₗ.[ℂ] H) (energy : ℝ)
    (hclosed : A.IsClosed) (hsym : A.IsFormalAdjoint A) (R : H →L[ℂ] H)
    {S : Set H} (hS : Dense S)
    (hInv : ∀ f ∈ S, ∃ h : R f∈A.domain,
      A ⟨R f,h⟩=(energy:ℂ) • R f-f) : IsResolventAt A (energy:ℂ) R := by
  let D : Set H := {f | (R f,(energy:ℂ) • R f-f)∈A.graph}
  have hDclosed : IsClosed D := hclosed.preimage
    (R.continuous.prodMk ((R.continuous.const_smul (energy:ℂ)).sub continuous_id))
  have hSD : S⊆D := by
    intro f hf
    obtain ⟨hd,hA⟩ := hInv f hf
    exact (A.mem_graph_iff).mpr ⟨⟨R f,hd⟩,rfl,hA⟩
  have hall (f : H) : f∈D := hDclosed.closure_subset_iff.mpr hSD (hS f)
  have hfull (f : H) : ∃ h : R f∈A.domain,
      A ⟨R f,h⟩=(energy:ℂ) • R f-f := by
    obtain ⟨⟨x,hxdom⟩,hx,hAx⟩ := (A.mem_graph_iff).mp (hall f)
    dsimp at hx hAx
    subst x
    exact ⟨hxdom,hAx⟩
  let hmem := fun f => (hfull f).choose
  have hright (f : H) : (energy:ℂ) • R f-A ⟨R f,hmem f⟩=f := by
    rw [(hfull f).choose_spec]
    abel
  have hker (x : A.domain) (hx : (energy:ℂ) • (x:H)-A x=0) : (x:H)=0 := by
    let v : A.domain := ⟨R (x:H),hmem (x:H)⟩
    have hv : (energy:ℂ) • (v:H)-A v=(x:H) := hright (x:H)
    have hxx : ⟪(x:H),(x:H)⟫_ℂ=0 := by
      calc
        _ = ⟪(energy:ℂ) • (v:H)-A v,(x:H)⟫_ℂ := by rw [hv]
        _ = ⟪(v:H),(energy:ℂ) • (x:H)-A x⟫_ℂ := by
          rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hsym v x]
          simp only [Complex.conj_ofReal]
        _ = 0 := by rw [hx,inner_zero_right]
    exact inner_self_eq_zero.mp hxx
  refine ⟨hmem,hright,fun x => ?_⟩
  let y : A.domain := ⟨R ((energy:ℂ) • (x:H)-A x),hmem _⟩
  have hy : (energy:ℂ) • (y:H)-A y=(energy:ℂ) • (x:H)-A x := hright _
  have hz : (energy:ℂ) • ((y-x : A.domain):H)-A (y-x)=0 := by
    rw [LinearPMap.map_sub]
    change (energy:ℂ) • ((y:H)-(x:H))-(A y-A x)=0
    rw [smul_sub]
    calc
      _ = ((energy:ℂ) • (y:H)-A y)-((energy:ℂ) • (x:H)-A x) := by abel
      _ = 0 := sub_eq_zero.mpr hy
  exact sub_eq_zero.mp (hker (y-x) hz)

#print axioms isResolventAt_of_dense_right_inverse

end Cantor.ThinSpectrum
