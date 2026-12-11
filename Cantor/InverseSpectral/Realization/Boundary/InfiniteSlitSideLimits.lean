module

public import Cantor.InverseSpectral.Realization.Boundary.InfiniteGapDerivative
public import Cantor.InverseSpectral.Realization.Boundary.CombCoordinates
public import Cantor.InverseSpectral.Comb.SlitSideInverse

/-! # Full inverse access to both physical sides of every original slit

The actual positive/negative boundary speeds proved from Hopf's lemma
feed the genuine Schwarz-reflection local-image theorem. Global interior
injectivity identifies its local inverse with the actual comb inverse.
The limits hold from the entire oriented side, including tangential paths.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly Metric Function
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {G kappa : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
  {s : ℕ→ℕ} (hs : StrictMono s)
  {Theta : ℂ→ℂ} (hTheta : DifferentiableOn ℂ Theta upperHalfPlaneSet)
  (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
  {c : ℕ→ℝ} (hc : ∀j,c j∈Icc (enum j).left (enum j).right)
  (hroot : ∀j,Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))
  (hinj : InjOn Theta upperHalfPlaneSet) (Pi : Comb.Data ℕ)
  (hmaps : MapsTo (spectralLimitExtension Theta) upperHalfPlaneSet Pi.domain)
  (hposition : ∀j,Pi.position j=infiniteSlitBase Theta c j)
  (hheight : ∀j,Pi.height j=infiniteSlitHeight D c j)

include ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv hc hroot hinj Pi hmaps hposition hheight

theorem tendsto_actual_original_inverse_left_half_gap (j : ℕ) {x : ℝ}
    (hx : x∈Ioo (enum j).left (c j)) :
    Tendsto (invFunOn (spectralLimitExtension Theta) upperHalfPlaneSet)
      (𝓝[{w : ℂ|w.re<Pi.position j}] (spectralLimitExtension Theta (x:ℂ))) (𝓝 (x:ℂ)) := by
  have hxgap : x∈(enum j).carrier := ⟨hx.1,hx.2.trans_le (hc j).2⟩
  let R : ℝ := min (x-(enum j).left) ((enum j).right-x)/2
  have hR : 0<R := half_pos (lt_min (sub_pos.mpr hxgap.1) (sub_pos.mpr hxgap.2))
  obtain ⟨d,hd,htrace⟩ := exists_positive_original_left_boundary_derivative enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hTheta hconv hc hroot hinj Pi hmaps hposition hheight j hx
  have hbase (t : ℝ) (ht : t∈Icc (enum j).left (enum j).right) :
      (spectralLimitExtension Theta (t:ℂ)).re=Pi.position j := by
    rw [hposition j,actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hTheta hconv hc hroot j t ht]
    simp [spectralGapBoundary]
  have hline (t : ℝ) (ht : |t-x|<R) :
      ((-I)*(spectralLimitExtension Theta (t:ℂ)-spectralLimitExtension Theta (x:ℂ))).im=0 := by
    have hdist := abs_lt.mp ht
    have hRa : R≤(x-(enum j).left)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hRb : R≤((enum j).right-x)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have htgap : t∈Icc (enum j).left (enum j).right := by constructor <;> linarith
    simp only [neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add,Complex.sub_re,hbase t htgap,hbase x (Ioo_subset_Icc_self hxgap),sub_self,neg_zero]
  have hFi : InjOn (spectralLimitExtension Theta) upperHalfPlaneSet := by
    intro z hz w hw heq
    apply hinj hz hw
    simpa only [spectralLimitExtension_eq hTheta hz,spectralLimitExtension_eq hTheta hw] using! heq
  have h := tendsto_inverse_from_oriented_boundary_side hR hd
    (continuousOn_actual_spectralLimitExtension enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv)
    (differentiableOn_spectralLimitExtension hTheta) hFi hline htrace
    (show (-I)*((d:ℂ)*I)=(d:ℂ) by ring_nf; simp)
  simpa only [neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,Complex.sub_re,hbase x (Ioo_subset_Icc_self hxgap),neg_sub,sub_pos] using! h

theorem tendsto_actual_original_inverse_right_half_gap (j : ℕ) {x : ℝ}
    (hx : x∈Ioo (c j) (enum j).right) :
    Tendsto (invFunOn (spectralLimitExtension Theta) upperHalfPlaneSet)
      (𝓝[{w : ℂ|Pi.position j<w.re}] (spectralLimitExtension Theta (x:ℂ))) (𝓝 (x:ℂ)) := by
  have hxgap : x∈(enum j).carrier := ⟨(hc j).1.trans_lt hx.1,hx.2⟩
  let R : ℝ := min (x-(enum j).left) ((enum j).right-x)/2
  have hR : 0<R := half_pos (lt_min (sub_pos.mpr hxgap.1) (sub_pos.mpr hxgap.2))
  obtain ⟨d,hd,htrace⟩ := exists_positive_original_right_boundary_derivative enum D labels ha hb hG
    hE hmin hU hk hk1 hden hs hTheta hconv hc hroot hinj Pi hmaps hposition hheight j hx
  have hbase (t : ℝ) (ht : t∈Icc (enum j).left (enum j).right) :
      (spectralLimitExtension Theta (t:ℂ)).re=Pi.position j := by
    rw [hposition j,actual_closed_gap_boundary_eq_graph enum D labels ha hb hG hE hmin hU
      hk hk1 hden hs hTheta hconv hc hroot j t ht]
    simp [spectralGapBoundary]
  have hline (t : ℝ) (ht : |t-x|<R) :
      (I*(spectralLimitExtension Theta (t:ℂ)-spectralLimitExtension Theta (x:ℂ))).im=0 := by
    have hdist := abs_lt.mp ht
    have hRa : R≤(x-(enum j).left)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hRb : R≤((enum j).right-x)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have htgap : t∈Icc (enum j).left (enum j).right := by constructor <;> linarith
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      Complex.sub_re,hbase t htgap,hbase x (Ioo_subset_Icc_self hxgap),sub_self]
  have hFi : InjOn (spectralLimitExtension Theta) upperHalfPlaneSet := by
    intro z hz w hw heq
    apply hinj hz hw
    simpa only [spectralLimitExtension_eq hTheta hz,spectralLimitExtension_eq hTheta hw] using! heq
  have h := tendsto_inverse_from_oriented_boundary_side hR hd
    (continuousOn_actual_spectralLimitExtension enum D labels ha hb hG hE hmin hU hk hk1 hden hs hTheta hconv)
    (differentiableOn_spectralLimitExtension hTheta) hFi hline htrace
    (show I*((d:ℂ)*(-I))=(d:ℂ) by ring_nf; simp)
  simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
    Complex.sub_re,hbase x (Ioo_subset_Icc_self hxgap),sub_pos] using! h

#print axioms tendsto_actual_original_inverse_left_half_gap
#print axioms tendsto_actual_original_inverse_right_half_gap

end Cantor.InverseSpectral.Realization.Boundary
