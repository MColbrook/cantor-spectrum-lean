module

public import Cantor.InverseSpectral.InfiniteAbel.AngularDivisors
public import Mathlib.Topology.Piecewise

/-! # Signed harmonic-coordinate contributions on a genuine gap circle

A continuous real function on a closed gap which vanishes at both ends
has a continuous signed lift to its two-sheet divisor circle. The lift
uses the positive sign on the first semicircle and the negative sign on
the second. Endpoint identifications are proved, not assumed away.
The supremum bound is unchanged, so a proved Green-function majorant can
be summed in the Banach space of functions on the entire divisor torus.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology BoundedContinuousFunction

def realGapNode (a b t : ℝ) : ℝ := a+(b-a)*(1-Real.cos t)/2

theorem continuous_realGapNode (a b : ℝ) : Continuous (realGapNode a b) :=
  continuous_const.add ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).div_const 2)

theorem realGapNode_mem_Icc {a b : ℝ} (hab : a≤b) (t : ℝ) :
    realGapNode a b t∈Icc a b := by
  have hlo := Real.neg_one_le_cos t
  have hhi := Real.cos_le_one t
  dsimp only [realGapNode]
  constructor <;> nlinarith

@[simp] theorem realGapNode_zero (a b : ℝ) : realGapNode a b 0=a := by simp [realGapNode]
@[simp] theorem realGapNode_pi (a b : ℝ) : realGapNode a b Real.pi=b := by simp [realGapNode];ring
@[simp] theorem realGapNode_two_pi (a b : ℝ) : realGapNode a b (2*Real.pi)=a := by
  simp [realGapNode]

def signedGapPath (a b : ℝ) (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  if t≤Real.pi then f (realGapNode a b t) else -f (realGapNode a b t)

theorem continuous_signedGapPath {a b : ℝ} {f : ℝ→ℝ}
    (hf : Continuous f) (hb : f b=0) : Continuous (signedGapPath a b f) := by
  apply continuous_if ?_ (hf.comp (continuous_realGapNode a b)).continuousOn
    (hf.comp (continuous_realGapNode a b)).neg.continuousOn
  intro t ht
  have htpi : t=Real.pi := by simpa only [show {t : ℝ|t≤Real.pi}=Iic Real.pi from rfl,
    frontier_Iic,mem_singleton_iff] using ht
  simp [htpi,hb]

def signedGapArc (a b : ℝ) (f : ℝ→ℝ) : Real.Angle→ℝ :=
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  AddCircle.liftIco (2*Real.pi) 0 (signedGapPath a b f)

theorem continuous_signedGapArc {a b : ℝ} {f : ℝ→ℝ}
    (hf : Continuous f) (ha : f a=0) (hb : f b=0) : Continuous (signedGapArc a b f) := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  apply AddCircle.liftIco_zero_continuous ?_ (continuous_signedGapPath hf hb).continuousOn
  simp [signedGapPath,ha,Real.pi_pos.le,show ¬2*Real.pi≤Real.pi by linarith [Real.pi_pos]]

theorem signedGapArc_coe {a b t : ℝ} {f : ℝ→ℝ} (ht : t∈Ico 0 (2*Real.pi)) :
    signedGapArc a b f (t:Real.Angle)=signedGapPath a b f t := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  exact AddCircle.liftIco_zero_coe_apply ht

theorem abs_signedGapArc_le {a b C : ℝ} {f : ℝ→ℝ} (hab : a≤b)
    (hbound : ∀x∈Icc a b,|f x|≤C) (theta : Real.Angle) :
    |signedGapArc a b f theta|≤C := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2*Real.pi) 0 theta
  change |signedGapPath a b f t|≤C
  have h := hbound (realGapNode a b t) (realGapNode_mem_Icc hab t)
  dsimp only [signedGapPath]
  split_ifs <;> simpa only [abs_neg] using h

def signedGapTerm {J : Type*} (a b : J→ℝ) (f : J→ℝ→ℝ)
    (hf : ∀j,Continuous (f j)) (ha : ∀j,f j (a j)=0) (hb : ∀j,f j (b j)=0)
    (j : J) : Divisors J→ᵇℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun theta=>signedGapArc (a j) (b j) (f j) (theta j),
      (continuous_signedGapArc (hf j) (ha j) (hb j)).comp (continuous_apply j)⟩

theorem norm_signedGapTerm_le {J : Type*} (a b : J→ℝ) (f : J→ℝ→ℝ)
    (hf : ∀j,Continuous (f j)) (ha : ∀j,f j (a j)=0) (hb : ∀j,f j (b j)=0)
    (hab : ∀j,a j≤b j) (C : J→ℝ) (hbound : ∀j,∀x∈Icc (a j) (b j),|f j x|≤C j)
    (j : J) : ‖signedGapTerm a b f hf ha hb j‖≤C j := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro theta
  exact abs_signedGapArc_le (hab j) (hbound j) (theta j)

#print axioms continuous_realGapNode
#print axioms realGapNode_mem_Icc
#print axioms realGapNode_zero
#print axioms realGapNode_pi
#print axioms realGapNode_two_pi
#print axioms continuous_signedGapPath
#print axioms continuous_signedGapArc
#print axioms signedGapArc_coe
#print axioms abs_signedGapArc_le
#print axioms norm_signedGapTerm_le

end Cantor.InverseSpectral.InfiniteAbel
