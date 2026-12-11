module

public import Cantor.Operators.RayGreenMajorant
public import Cantor.InverseSpectral.HomogeneousPW.DenjoyBarriers
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicExhaustion

/-! # Constructed unbounded finite Denjoy Green exhaustion

The stages are actual bounded-domain Perron Green functions, clipped to
zero outside their domains and at their pole. Every real pole off the
actual finite-band set lies below the proved final spectral ray. The
literal slit-ray majorant proves pointwise boundedness of the monotone
stages; no unbounded Green existence or boundedness is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open Cantor.Operators
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def unboundedDenjoyDomain : Set ℂ := D.complexFiniteBandsᶜ

def finalBandRayStart : ℝ := 1+∑j : Fin N,D.right j

theorem finalBandRayStart_pos : 0<D.finalBandRayStart := by
  have hsum : 0≤∑j : Fin N,D.right j :=
    Finset.sum_nonneg (fun j _=>(D.left_pos j).le.trans (D.width_pos j).le)
  dsimp [finalBandRayStart]
  linarith

theorem right_lt_finalBandRayStart (j : Fin N) : D.right j<D.finalBandRayStart := by
  have h := Finset.single_le_sum (fun i _=>(D.left_pos i).le.trans (D.width_pos i).le)
    (Finset.mem_univ j)
  dsimp [finalBandRayStart]
  linarith

theorem realRay_finalBandRayStart_subset : realRay D.finalBandRayStart⊆D.complexFiniteBands := by
  intro z hz
  refine ⟨hz.1,?_,?_⟩
  · exact D.finalBandRayStart_pos.le.trans hz.2
  · intro hgap
    obtain ⟨j,hj⟩ := mem_iUnion.mp hgap
    exact (hj.2.trans (D.right_lt_finalBandRayStart j)).not_ge hz.2

theorem real_pole_lt_finalBandRayStart {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) :
    p<D.finalBandRayStart := by
  by_contra hn
  exact hp (D.realRay_finalBandRayStart_subset ⟨by simp,by simpa using le_of_not_gt hn⟩)

def denjoyGreenRadius (p : ℝ) (n : ℕ) : ℝ := ‖(p:ℂ)‖+(n:ℝ)+1

def denjoyGreenStage (p : ℝ) (n : ℕ) (z : ℂ) : ℝ := by
  classical
  exact if z∈D.boundedDenjoyDomain (denjoyGreenRadius p n) ∧ z≠(p:ℂ)
    then perronGreen (D.boundedDenjoyDomain (denjoyGreenRadius p n)) (p:ℂ) z else 0

def finiteDenjoyGreen (p : ℝ) (z : ℂ) : ℝ := ⨆n : ℕ,D.denjoyGreenStage p n z

theorem real_pole_mem_boundedDenjoy {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (n : ℕ) :
    (p:ℂ)∈D.boundedDenjoyDomain (denjoyGreenRadius p n) := by
  refine ⟨?_,hp⟩
  rw [mem_ball,dist_zero_right]
  dsimp [denjoyGreenRadius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem denjoyGreenStage_nonneg {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (n : ℕ) (z : ℂ) :
    0≤D.denjoyGreenStage p n z := by
  classical
  unfold denjoyGreenStage
  split_ifs with hz
  · exact perronGreen_nonneg (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
      (D.real_pole_mem_boundedDenjoy hp n) hz.1 hz.2
  · exact le_rfl

theorem denjoyGreenStage_mono {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (z : ℂ) :
    Monotone (fun n=>D.denjoyGreenStage p n z) := by
  classical
  intro n m hnm
  have hrad : denjoyGreenRadius p n≤denjoyGreenRadius p m := by
    dsimp [denjoyGreenRadius]
    have hc : (n:ℝ)≤m := by exact_mod_cast hnm
    linarith
  have hsub : D.boundedDenjoyDomain (denjoyGreenRadius p n)⊆
      D.boundedDenjoyDomain (denjoyGreenRadius p m) :=
    fun w hw=>⟨ball_subset_ball hrad hw.1,hw.2⟩
  by_cases hz : z∈D.boundedDenjoyDomain (denjoyGreenRadius p n) ∧ z≠(p:ℂ)
  · have hzm : z∈D.boundedDenjoyDomain (denjoyGreenRadius p m) ∧ z≠(p:ℂ) := ⟨hsub hz.1,hz.2⟩
    simpa only [denjoyGreenStage,if_pos hz,if_pos hzm] using
      (perronGreen_mono (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
      (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _) hsub
      (D.boundedDenjoyDomain_barriers _) (D.real_pole_mem_boundedDenjoy hp n) (subset_closure hz.1))
  · simpa only [denjoyGreenStage,if_neg hz] using D.denjoyGreenStage_nonneg hp m z

theorem denjoyGreenStage_le_rayGreen {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    (n : ℕ) {z : ℂ} (hz : z≠(p:ℂ)) :
    D.denjoyGreenStage p n z≤rayGreen D.finalBandRayStart p z := by
  classical
  unfold denjoyGreenStage
  split_ifs with hzin
  · exact perronGreen_le_rayGreen (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
      (D.real_pole_lt_finalBandRayStart hp) (D.real_pole_mem_boundedDenjoy hp n)
      (fun w hw hwray=>hw.2 (D.realRay_finalBandRayStart_subset hwray)) (subset_closure hzin.1)
  · exact rayGreen_nonneg (D.real_pole_lt_finalBandRayStart hp) hz

theorem bddAbove_denjoyGreenStages {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (z : ℂ) :
    BddAbove (range (fun n=>D.denjoyGreenStage p n z)) := by
  classical
  by_cases hz : z=(p:ℂ)
  · refine ⟨0,?_⟩
    rintro a ⟨n,rfl⟩
    simp only [denjoyGreenStage,hz,ne_eq,not_true_eq_false,and_false,if_false,le_rfl]
  · exact ⟨rayGreen D.finalBandRayStart p z,by rintro a ⟨n,rfl⟩;exact D.denjoyGreenStage_le_rayGreen hp n hz⟩

theorem finiteDenjoyGreen_nonneg {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (z : ℂ) :
    0≤D.finiteDenjoyGreen p z :=
  (D.denjoyGreenStage_nonneg hp 0 z).trans (le_ciSup (D.bddAbove_denjoyGreenStages hp z) 0)

theorem finiteDenjoyGreen_le_rayGreen {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    {z : ℂ} (hz : z≠(p:ℂ)) :
    D.finiteDenjoyGreen p z≤rayGreen D.finalBandRayStart p z :=
  ciSup_le (fun n=>D.denjoyGreenStage_le_rayGreen hp n hz)

#print axioms finalBandRayStart_pos
#print axioms right_lt_finalBandRayStart
#print axioms realRay_finalBandRayStart_subset
#print axioms real_pole_lt_finalBandRayStart
#print axioms real_pole_mem_boundedDenjoy
#print axioms denjoyGreenStage_nonneg
#print axioms denjoyGreenStage_mono
#print axioms denjoyGreenStage_le_rayGreen
#print axioms bddAbove_denjoyGreenStages
#print axioms finiteDenjoyGreen_nonneg
#print axioms finiteDenjoyGreen_le_rayGreen

end Cantor.InverseSpectral.Realization.FiniteGapData
