module

public import Cantor.InverseSpectral.Realization.CriticalLogUniform

/-! # Actual compact-uniform limits of the finite spectral differentials

All finite maps are the actual critical differentials already constructed.
Only the selected critical roots converge; the physical endpoints are the
exact original finite prefixes. The actual scalar infinite product is the
exponential of its proved summable logarithm, not a supplied holomorphic
limit function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set
open scoped BigOperators Topology

def infiniteCriticalDifferential (a b c : ℕ→ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.log z/2+∑'j, (Complex.log (z-(c j : ℂ))-
    (Complex.log (z-(a j : ℂ))+Complex.log (z-(b j : ℂ)))/2))/2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  (Z : C(X,ℂ)) (hZ : ∀x, 0<(Z x).im)

def criticalBaseLogMap : C(X,ℂ) where
  toFun x := -Complex.log (Z x)/2
  continuous_toFun :=
    (Z.continuous.clog (fun x => Complex.mem_slitPlane_iff.mpr (Or.inr (hZ x).ne'))).neg.div_const 2

def finiteCriticalLogMap {n : ℕ} (D : FiniteGapData n) : C(X,ℂ) :=
  criticalBaseLogMap Z hZ+∑i : Fin n, criticalGapLogMap Z hZ (D.left i) (D.right i) (D.criticalRoot i)

theorem finiteCriticalLogMap_apply {n : ℕ} (D : FiniteGapData n) (x : X) :
    finiteCriticalLogMap Z hZ D x=D.criticalDifferentialLog (Z x) := by
  simp only [finiteCriticalLogMap,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  rfl

def infiniteCriticalLogMap (a b c : ℕ→ℝ) : C(X,ℂ) :=
  criticalBaseLogMap Z hZ+∑'j, criticalGapLogMap Z hZ (a j) (b j) (c j)

theorem infiniteCriticalLogMap_apply (a b c : ℕ→ℝ)
    (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
    {delta : ℝ} (hd : 0<delta) (hlower : ∀x, delta≤(Z x).im) (x : X) :
    infiniteCriticalLogMap Z hZ a b c x= -Complex.log (Z x)/2+
      ∑'j, (Complex.log (Z x-(c j : ℂ))-
        (Complex.log (Z x-(a j : ℂ))+Complex.log (Z x-(b j : ℂ)))/2) := by
  have hsmap : Summable (fun j => criticalGapLogMap Z hZ (a j) (b j) (c j)) :=
    (hs.div_const (2*delta)).of_norm_bounded (fun j =>
      norm_criticalGapLogMap_le Z hZ hd hlower (hc j).1 (hc j).2)
  have heval := (ContinuousMap.evalCLM (R := ℂ) x).map_tsum hsmap
  simp only [ContinuousMap.evalCLM_apply] at heval
  change -Complex.log (Z x)/2+(∑'j, criticalGapLogMap Z hZ (a j) (b j) (c j)) x=_
  rw [heval]
  rfl

theorem finiteCriticalLogMap_eq_prefix (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b : ℕ→ℝ)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val) (n : ℕ) :
    finiteCriticalLogMap Z hZ (D n)=criticalBaseLogMap Z hZ+
      ∑j∈Finset.range n, criticalGapLogMap Z hZ (a j) (b j) (extendedCriticalRoot D labels a n j) := by
  unfold finiteCriticalLogMap
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (labels n).sum_comp (fun i : Fin n =>
    criticalGapLogMap Z hZ ((D n).left i) ((D n).right i) ((D n).criticalRoot i))]
  apply Finset.sum_congr rfl
  intro j _
  rw [ha,hb]
  simp only [extendedCriticalRoot,dif_pos j.isLt]

theorem tendsto_finiteCriticalLogMaps (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b c : ℕ→ℝ)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
    (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
    (s : ℕ→ℕ) (hsmono : StrictMono s)
    (hlim : ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j)))
    {delta : ℝ} (hd : 0<delta) (hlower : ∀x, delta≤(Z x).im) :
    Tendsto (fun n => finiteCriticalLogMap Z hZ (D (s n))) atTop
      (𝓝 (infiniteCriticalLogMap Z hZ a b c)) := by
  have hsum := tendsto_criticalGapLog_prefix Z hZ a b c
    (fun n j => extendedCriticalRoot D labels a (s n) j) s hsmono.tendsto_atTop hs hc
    (fun n j => extendedCriticalRoot_mem D labels a b
      (fun j => (hc j).1.trans (hc j).2) ha hb (s n) j) hlim hd hlower
  have hbase : Tendsto (fun _ : ℕ => criticalBaseLogMap Z hZ) atTop (𝓝 (criticalBaseLogMap Z hZ)) :=
    tendsto_const_nhds
  convert hbase.add hsum using 1
  · funext n
    exact finiteCriticalLogMap_eq_prefix Z hZ D labels a b ha hb (s n)
  · rfl

include hZ in
theorem tendstoUniformly_criticalDifferential (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b c : ℕ→ℝ)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
    (hs : Summable (fun j => b j-a j)) (hc : ∀j, c j∈Icc (a j) (b j))
    (s : ℕ→ℕ) (hsmono : StrictMono s)
    (hlim : ∀j, Tendsto (fun n => extendedCriticalRoot D labels a (s n) j) atTop (𝓝 (c j)))
    {delta : ℝ} (hd : 0<delta) (hlower : ∀x, delta≤(Z x).im) :
    TendstoUniformly (fun n x => (D (s n)).criticalDifferential (Z x))
      (fun x => infiniteCriticalDifferential a b c (Z x)) atTop := by
  let Exp : C(ℂ,ℂ) := ⟨Complex.exp,Complex.continuous_exp⟩
  have hlog := tendsto_finiteCriticalLogMaps Z hZ D labels a b c ha hb hs hc s hsmono hlim hd hlower
  have hexp := ((ContinuousMap.continuous_postcomp Exp).continuousAt.tendsto.comp hlog).const_smul (1/2 : ℂ)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hexp
  convert hu using 1
  · funext n x
    simp only [ContinuousMap.smul_apply,ContinuousMap.comp_apply,finiteCriticalLogMap_apply,
      Exp,ContinuousMap.coe_mk,smul_eq_mul,FiniteGapData.criticalDifferential,Function.comp_def]
    ring
  · funext x
    rw [ContinuousMap.smul_apply,ContinuousMap.comp_apply,
      infiniteCriticalLogMap_apply Z hZ a b c hs hc hd hlower x]
    change Complex.exp (-Complex.log (Z x)/2+∑'j, (Complex.log (Z x-(c j : ℂ))-
      (Complex.log (Z x-(a j : ℂ))+Complex.log (Z x-(b j : ℂ)))/2))/2=(1/2 : ℂ)*_
    dsimp only [Exp,ContinuousMap.coe_mk]
    ring

#print axioms finiteCriticalLogMap_apply
#print axioms infiniteCriticalLogMap_apply
#print axioms finiteCriticalLogMap_eq_prefix
#print axioms tendsto_finiteCriticalLogMaps
#print axioms tendstoUniformly_criticalDifferential

end Cantor.InverseSpectral.Realization
