module

public import Cantor.EuclideanTensor.ProductAction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual finite Euclidean coordinate splitting and separated potentials. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open scoped BoundedContinuousFunction

abbrev CoordinateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def splitCoordinates (n m : ℕ) : CoordinateSpace (n+m) ≃ₗᵢ[ℝ]
    EuclideanProd (CoordinateSpace n) (CoordinateSpace m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n⊕Fin m=>ℝ))

@[simp] theorem splitCoordinates_fst (n m : ℕ) (x : CoordinateSpace (n+m)) (i : Fin n) :
    (splitCoordinates n m x).fst i=x (Fin.castAdd m i) := by
  simp [splitCoordinates,LinearIsometryEquiv.piLpCongrLeft_apply,
    PiLp.sumPiLpEquivProdLpPiLp,Equiv.piCongrLeft']

@[simp] theorem splitCoordinates_snd (n m : ℕ) (x : CoordinateSpace (n+m)) (i : Fin m) :
    (splitCoordinates n m x).snd i=x (Fin.natAdd n i) := by
  simp [splitCoordinates,LinearIsometryEquiv.piLpCongrLeft_apply,
    PiLp.sumPiLpEquivProdLpPiLp,Equiv.piCongrLeft']

def singleCoordinate : CoordinateSpace 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1=>ℝ)).toLinearEquiv
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2]

@[simp] theorem singleCoordinate_apply (x : CoordinateSpace 1) : singleCoordinate x=x 0 := by
  simp [singleCoordinate,PiLp.equivOfUnique]

def summedPotential {n : ℕ} (V : Fin n→(ℝ→ᵇℝ)) : CoordinateSpace n→ᵇℝ :=
  ∑ i, (V i).compContinuous
    ⟨fun x=>x i,(PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin n=>ℝ) i).continuous⟩

@[simp] theorem summedPotential_apply {n : ℕ} (V : Fin n→(ℝ→ᵇℝ)) (x : CoordinateSpace n) :
    summedPotential V x=∑ i,V i (x i) := by
  simp [summedPotential]
  rfl

theorem summedPotential_split {n m : ℕ} (V : Fin (n+m)→(ℝ→ᵇℝ))
    (x : CoordinateSpace (n+m)) :
    summedPotential V x=
      separatedPotential (summedPotential (fun i=>V (Fin.castAdd m i)))
        (summedPotential (fun i=>V (Fin.natAdd n i))) (splitCoordinates n m x) := by
  simp only [separatedPotential_apply,summedPotential_apply,splitCoordinates_fst,
    splitCoordinates_snd,Fin.sum_univ_add]

#print axioms splitCoordinates
#print axioms summedPotential_split

end Cantor.EuclideanTensor
