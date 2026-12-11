module

public import Cantor.InverseSpectral.Comb.Symmetric.RetainedSlitEndpoints
public import Cantor.InverseSpectral.Comb.Symmetric.MartinConvergence

/-! # Every retained original gap has actual corrected endpoint convergence

The original enumeration may differ from physical left-to-right order.
The genuine finite relabeling picks the retained index after a fixed
tail. All physical side approximation and compactness premises are
discharged by the actual retained-slit theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem corrected_prefix_actual_labeled_endpoint_tails (Q : Comb.Data ℕ)
    (labels : ∀n,Fin n≃Fin n) (D : ∀n,FiniteGapData n)
    {A : ℂ → ℂ} {a b c : ℕ → ℝ} {G : ℝ}
    (hc : ∀j,c j∈Ioo (a j) (b j))
    (hbase : ∀n (i : Fin n),(D n).finiteSlitBase i=Q.position ((labels n).symm i).val)
    (hheight : ∀n (i : Fin n),(D n).finiteSlitHeight i=Q.height ((labels n).symm i).val)
    (hG : ∀n,(∑i : Fin n,((D n).right i-(D n).left i))≤G)
    {s : ℕ → ℕ} (hs : StrictMono s)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {w : ℂ|0≤w.im})
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet Q.domain)
    (hmono : Monotone (fun x : ℝ => (A (x:ℂ)).re))
    (hleftValue : ∀j,A (a j:ℂ)=(Q.position j:ℂ))
    (hrightValue : ∀j,A (b j:ℂ)=(Q.position j:ℂ))
    (hleftHeight : ∀j,∀x∈Ioo (a j) (c j),(A (x:ℂ)).im∈Ioo 0 (Q.height j))
    (hrightHeight : ∀j,∀x∈Ioo (c j) (b j),(A (x:ℂ)).im∈Ioo 0 (Q.height j))
    (hleftSide : ∀j,∀x∈Ioo (a j) (c j),Tendsto (invFunOn A upperHalfPlaneSet)
      (𝓝[{w : ℂ|w.re<Q.position j}] (A (x:ℂ))) (𝓝 (x:ℂ)))
    (hrightSide : ∀j,∀x∈Ioo (c j) (b j),Tendsto (invFunOn A upperHalfPlaneSet)
      (𝓝[{w : ℂ|Q.position j<w.re}] (A (x:ℂ))) (𝓝 (x:ℂ))) :
    ∀j : ℕ,∃n0 : ℕ,∃i : ∀n,Fin (s (n+n0)), (∀n,((labels (s (n+n0))).symm (i n)).val=j) ∧
      Tendsto (fun n => (D (s (n+n0))).left (i n)) atTop (𝓝 (a j)) ∧
      Tendsto (fun n => (D (s (n+n0))).right (i n)) atTop (𝓝 (b j)) := by
  intro j
  let n0 : ℕ := j+1
  have hj (n : ℕ) : j<s (n+n0) := by
    have h : n+n0≤s (n+n0) := hs.id_le (n+n0)
    dsimp only [n0] at *
    omega
  let i : ∀n,Fin (s (n+n0)) := fun n => labels (s (n+n0)) ⟨j,hj n⟩
  have hiBase (n : ℕ) : (D (s (n+n0))).finiteSlitBase (i n)=Q.position j := by
    rw [hbase]
    simp [i]
  have hiHeight (n : ℕ) : (D (s (n+n0))).finiteSlitHeight (i n)=Q.height j := by
    rw [hheight]
    simp [i]
  have hshift : StrictMono (fun n : ℕ => n+n0) := fun i j hij => Nat.add_lt_add_right hij n0
  have hApos : ∀w∈upperHalfPlaneSet,0<(A w).im := fun w hw => (hAb.mapsTo hw).2.1
  have hfiber : ∀x : ℝ,(A (x:ℂ)).re=Q.position j ↔ x∈Icc (a j) (b j) :=
    real_plateau_fiber_of_zero_endpoints hAc hAd hApos hmono ((hc j).1.trans (hc j).2)
      (hleftValue j) (hrightValue j)
  have hlim := tendsto_endpoints_of_exact_retained_slit Q (fun n => D (s (n+n0))) i j
    (hc j).1 (hc j).2 hiBase hiHeight
    (fun n => corrected_prefix_domain_cover Q labels D hbase hheight (s (n+n0)))
    (fun n => hG (s (n+n0))) (locallyUniform_subsequence hconv hshift.tendsto_atTop)
    hAc hApos hAb hfiber (hleftHeight j) (hrightHeight j) (hleftSide j) (hrightSide j)
  refine ⟨n0,i,?_,?_,?_⟩
  · intro n
    simp [i]
  · exact (continuous_fst.tendsto (a j,b j)).comp hlim
  · exact (continuous_snd.tendsto (a j,b j)).comp hlim

#print axioms corrected_prefix_actual_labeled_endpoint_tails

end Cantor.InverseSpectral.Comb

