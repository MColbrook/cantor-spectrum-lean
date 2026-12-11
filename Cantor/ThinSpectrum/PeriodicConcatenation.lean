module

public import Cantor.ThinSpectrum.Plateau
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.Ring

/-!
# Actual continuous periodic concatenation

Disjoint explicit plateau weights splice finitely many potentials into a
base potential. The perturbation vanishes near the cell endpoints and its
circle-periodization is continuous. Its uniform norm is bounded by the largest
input perturbation; on every prescribed closed block the result equals that
block's potential exactly.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set
open scoped BoundedContinuousFunction

variable {ι : Type*} [Fintype ι]

def concatenationError (V : ℝ →ᵇ ℝ) (W : ι → ℝ →ᵇ ℝ) (a b : ι → ℝ)
    (d x : ℝ) : ℝ := ∑ i, plateau (a i) (b i) d x*(W i x-V x)

theorem continuous_concatenationError (V : ℝ →ᵇ ℝ) (W : ι → ℝ →ᵇ ℝ)
    (a b : ι → ℝ) (d : ℝ) : Continuous (concatenationError V W a b d) := by
  unfold concatenationError plateau
  fun_prop

theorem concatenationError_eq_single (V : ℝ →ᵇ ℝ) (W : ι → ℝ →ᵇ ℝ)
    {a b : ι → ℝ} {d x : ℝ} (hd : 0 < d)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (a i-d) (b i+d)) (Ioo (a j-d) (b j+d)))
    {j : ι} (hj : plateau (a j) (b j) d x≠0) :
    concatenationError V W a b d x=plateau (a j) (b j) d x*(W j x-V x) := by
  classical
  unfold concatenationError
  apply Finset.sum_eq_single j
  · intro i _ hij
    rw [plateau_eq_zero_of_disjoint hd (hdisj (Ne.symm hij)) hj,zero_mul]
  · simp

theorem concatenationError_norm_le (V : ℝ →ᵇ ℝ) (W : ι → ℝ →ᵇ ℝ)
    {a b : ι → ℝ} {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (a i-d) (b i+d)) (Ioo (a j-d) (b j+d)))
    (hbound : ∀ i x, ‖W i x-V x‖ ≤ D) (x : ℝ) :
    ‖concatenationError V W a b d x‖ ≤ D := by
  classical
  by_cases hex : ∃ j, plateau (a j) (b j) d x≠0
  · obtain ⟨j,hj⟩ := hex
    rw [concatenationError_eq_single V W hd hdisj hj,norm_mul,
      Real.norm_of_nonneg (plateau_nonneg _ _ _ _)]
    exact (mul_le_mul (plateau_le_one _ _ _ _) (hbound j x) (norm_nonneg _)
      (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul D)
  · have hz : concatenationError V W a b d x=0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : plateau (a i) (b i) d x=0 := by
        by_contra h
        exact hex ⟨i,h⟩
      rw [hi,zero_mul]
    simpa only [hz,norm_zero] using hD

theorem exists_periodic_concatenation (V : ℝ →ᵇ ℝ) (W : ι → ℝ →ᵇ ℝ)
    {a b : ι → ℝ} {d D L : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hL : 0 < L)
    (hper : Function.Periodic (V : ℝ → ℝ) L)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (a i-d) (b i+d)) (Ioo (a j-d) (b j+d)))
    (hleft : ∀ i, 0 ≤ a i-d) (hright : ∀ i, b i+d ≤ L)
    (hbound : ∀ i x, ‖W i x-V x‖ ≤ D) :
    ∃ U : ℝ →ᵇ ℝ, Function.Periodic (U : ℝ → ℝ) L ∧ ‖U-V‖ ≤ D ∧
      ∀ i, EqOn U (W i) (Icc (a i) (b i)) := by
  classical
  let raw := concatenationError V W a b d
  have hrawc : Continuous raw := continuous_concatenationError V W a b d
  have hraw0 : raw 0=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [plateau_eq_zero_of_left hd (hleft i),zero_mul]
  have hrawL : raw L=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [plateau_eq_zero_of_right hd (hright i),zero_mul]
  let : Fact (0 < L) := ⟨hL⟩
  let g : ℝ → ℝ := fun x => AddCircle.liftIco L 0 raw (x : AddCircle L)
  have hgc : Continuous g := (AddCircle.liftIco_zero_continuous
    (hraw0.trans hrawL.symm) hrawc.continuousOn).comp (by fun_prop)
  have hgbound (x : ℝ) : ‖g x‖ ≤ D :=
    concatenationError_norm_le V W hd hD hdisj hbound _
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hgc D hgbound
  let U := V+G
  refine ⟨U,?_,?_,?_⟩
  · intro x
    change V (x+L)+g (x+L)=V x+g x
    rw [hper x]
    dsimp only [g]
    rw [AddCircle.coe_add_period]
  · have heq : U-V=G := by dsimp only [U]; abel
    rw [heq]
    exact (BoundedContinuousFunction.norm_le hD).mpr hgbound
  · intro i x hx
    have hxi : x∈Ico 0 L := ⟨by linarith [hx.1,hleft i],by linarith [hx.2,hright i]⟩
    have hp : plateau (a i) (b i) d x=1 := plateau_eq_one hd hx
    have hraw : raw x=W i x-V x := by
      dsimp only [raw]
      rw [concatenationError_eq_single V W hd hdisj (by rw [hp]; norm_num),hp,one_mul]
    change V x+g x=W i x
    dsimp only [g]
    rw [AddCircle.liftIco_zero_coe_apply hxi,hraw]
    ring

#print axioms concatenationError_norm_le
#print axioms exists_periodic_concatenation

end Cantor.ThinSpectrum
