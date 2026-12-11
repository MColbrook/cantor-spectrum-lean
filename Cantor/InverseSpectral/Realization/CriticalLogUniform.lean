module

public import Cantor.InverseSpectral.Realization.GapExhaustion
public import Cantor.InverseSpectral.CriticalDifferentialBounds
public import Cantor.InverseSpectral.Realization.FiniteBandLimit
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Genuine compact-uniform critical-logarithm convergence

Convergence of the actual finite critical roots in each physical gap, plus
summability of the original physical widths, gives convergence in the
Banach space of continuous functions on every compact upper-half-plane
parameter space. The finite prefix sizes may follow any sequence tending
to infinity, including an extracted strict subsequence.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set
open scoped BigOperators Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (Z : C(X,ℂ)) (hZ : ∀x, 0<(Z x).im)

def criticalGapLogMap (a b c : ℝ) : C(X,ℂ) where
  toFun x := Complex.log (Z x-(c : ℂ))-
    (Complex.log (Z x-(a : ℂ))+Complex.log (Z x-(b : ℂ)))/2
  continuous_toFun := by
    have hlog (r : ℝ) : Continuous (fun x => Complex.log (Z x-(r : ℂ))) :=
      (Z.continuous.sub continuous_const).clog (fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using (hZ x).ne')))
    exact (hlog c).sub (((hlog a).add (hlog b)).div_const 2)

theorem continuous_criticalGapLogMap (a b : ℝ) :
    Continuous (fun c : ℝ => criticalGapLogMap Z hZ a b c) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hbase : Continuous (fun p : ℝ×X => Z p.2-(p.1 : ℂ)) :=
    (Z.continuous.comp continuous_snd).sub (Complex.continuous_ofReal.comp continuous_fst)
  have hlog (r : ℝ) : Continuous (fun p : ℝ×X => Complex.log (Z p.2-(r : ℂ))) :=
    ((Z.continuous.comp continuous_snd).sub continuous_const).clog (fun p =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using (hZ p.2).ne')))
  exact (hbase.clog (fun p => Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa using (hZ p.2).ne')))).sub (((hlog a).add (hlog b)).div_const 2)

theorem norm_criticalGapLogMap_le {a b c delta : ℝ} (hd : 0<delta)
    (hlower : ∀x, delta≤(Z x).im) (hac : a≤c) (hcb : c≤b) :
    ‖criticalGapLogMap Z hZ a b c‖≤(b-a)/(2*delta) := by
  apply (ContinuousMap.norm_le _ (div_nonneg (sub_nonneg.mpr (hac.trans hcb)) (by positivity))).mpr
  intro x
  exact (Cantor.InverseSpectral.norm_critical_gap_log_le (hZ x) hac hcb).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr (hac.trans hcb)) (by positivity)
      (mul_le_mul_of_nonneg_left (hlower x) (by norm_num)))

theorem tendsto_criticalGapLog_prefix (a b c : ℕ→ℝ) (cN : ℕ→ℕ→ℝ)
    (sizes : ℕ→ℕ) (hsizes : Tendsto sizes atTop atTop)
    (hs : Summable (fun j => b j-a j))
    (hc : ∀j, c j∈Icc (a j) (b j))
    (hcN : ∀n j, cN n j∈Icc (a j) (b j))
    (hlim : ∀j, Tendsto (fun n => cN n j) atTop (𝓝 (c j)))
    {delta : ℝ} (hd : 0<delta) (hlower : ∀x, delta≤(Z x).im) :
    Tendsto (fun n => ∑j∈Finset.range (sizes n), criticalGapLogMap Z hZ (a j) (b j) (cN n j))
      atTop (𝓝 (∑'j, criticalGapLogMap Z hZ (a j) (b j) (c j))) := by
  classical
  let bound : ℕ→ℝ := fun j => (b j-a j)/(2*delta)
  have hbound : Summable bound := hs.div_const (2*delta)
  let f : ℕ→ℕ→C(X,ℂ) := fun n j =>
    if j<sizes n then criticalGapLogMap Z hZ (a j) (b j) (cN n j) else 0
  have hf (n j : ℕ) : ‖f n j‖≤bound j := by
    dsimp only [f,bound]
    split_ifs
    · exact norm_criticalGapLogMap_le Z hZ hd hlower (hcN n j).1 (hcN n j).2
    · simpa only [norm_zero] using div_nonneg (sub_nonneg.mpr ((hc j).1.trans (hc j).2))
        (by positivity : (0 : ℝ)≤2*delta)
  have hflim (j : ℕ) : Tendsto (fun n => f n j) atTop
      (𝓝 (criticalGapLogMap Z hZ (a j) (b j) (c j))) := by
    apply (((continuous_criticalGapLogMap Z hZ (a j) (b j)).tendsto (c j)).comp (hlim j)).congr'
    filter_upwards [hsizes.eventually (eventually_gt_atTop j)] with n hn
    simp only [f,ite_eq_left hn,Function.comp_def]
  have h := tendsto_tsum_of_dominated_convergence hbound hflim (Filter.Eventually.of_forall hf)
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro n
  change (∑'j, f n j)=∑j∈Finset.range (sizes n), criticalGapLogMap Z hZ (a j) (b j) (cN n j)
  rw [tsum_eq_sum (s := Finset.range (sizes n)) (fun j hj => by
    have hnot : ¬j<sizes n := fun hlt => hj (Finset.mem_range.mpr hlt)
    simp only [f,ite_eq_right hnot])]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [f,ite_eq_left (Finset.mem_range.mp hj)]

#print axioms continuous_criticalGapLogMap
#print axioms norm_criticalGapLogMap_le
#print axioms tendsto_criticalGapLog_prefix

end Cantor.InverseSpectral.Realization
