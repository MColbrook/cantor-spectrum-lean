module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeProduct

/-! # Actual recovery of every divisor node from its Cauchy transform

At every real point of a selected gap the actual transform is (t-x_k)
times a strictly positive real factor. The reference point is included
using the genuine removable divided slope. Endpoint nodes are recovered
by interior sign comparisons; no boundary value at the endpoint is
assumed. This is a node recovery theorem, not an Abel injectivity axiom.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

theorem real_cauchy_divisor_gap_factorization
    {mu nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu] (hmu : mu≠0)
    {a b c x : ℕ→ℝ} (hnullM : ∀j,mu (Ioo (a j) (b j))=0)
    (hnullN : ∀j,nu (Ioo (a j) (b j))=0)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hs : Summable (fun j => |c j-x j|))
    (hrep : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z)
    (k : ℕ) {t : ℝ} (ht : t∈Ioo (a k) (b k)) :
    ∃A : ℝ,0<A ∧ (resolventTransform nu (t:ℂ)).re=(t-x k)*A := by
  let delta : ℝ := min (t-a k) (b k-t)/2
  have hd : 0<delta := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have hsep (n : ℕ) (hn : n≠k) : 2*delta≤|t-c n| := by
    have h := other_gap_node_distance hdisj hc hn ht (Ioo_subset_Icc_self (hc n))
    dsimp only [delta]
    linarith
  have htail := continuousAt_gapTailProduct hs k hd hsep
  obtain ⟨P,hP,hreal⟩ := gapTailProduct_real_pos hs k hd
    (fun n hn => (by linarith [hsep n hn]))
    (fun n hn => other_gap_real_factor_pos hdisj hc hx hn ht)
  have hQ := continuousAt_reduced_cauchy_zero (hnullM k) (hc k) ht
  have hN := (hasDerivAt_resolventTransform (μ:=nu) (t:ℂ)
    (complex_not_mem_image_support (not_mem_support_of_null_gap (hnullN k) ht))).continuousAt
  have hR : ContinuousAt (fun z : ℂ =>
      (z-(x k:ℂ))*dslope (resolventTransform mu) (c k:ℂ) z*gapTailProduct c x k z) (t:ℂ) :=
    ((continuousAt_id.sub continuousAt_const).mul hQ).mul htail
  have hpath : Tendsto (fun y : ℝ => (t:ℂ)+(y:ℂ)*I) (𝓝[>] (0:ℝ)) (𝓝 (t:ℂ)) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      ((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add (t:ℂ)
        |>.mono_left nhdsWithin_le_nhds
  have heq : (fun y : ℝ => resolventTransform nu ((t:ℂ)+(y:ℂ)*I))=ᶠ[𝓝[>] (0:ℝ)]
      (fun y => (((t:ℂ)+(y:ℂ)*I)-(x k:ℂ))*
        dslope (resolventTransform mu) (c k:ℂ) ((t:ℂ)+(y:ℂ)*I)*
          gapTailProduct c x k ((t:ℂ)+(y:ℂ)*I)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have him : (((t:ℂ)+(y:ℂ)*I)).im≠0 := by simpa using ne_of_gt hy
    exact (hrep _ him).trans (cauchy_divisor_product_eq_reduced hs k (hzero k) him)
  have hactual : resolventTransform nu (t:ℂ)=
      ((t:ℂ)-(x k:ℂ))*dslope (resolventTransform mu) (c k:ℂ) (t:ℂ)*gapTailProduct c x k (t:ℂ) :=
    tendsto_nhds_unique (hN.tendsto.comp hpath) ((hR.tendsto.comp hpath).congr' heq.symm)
  have hQpos := reduced_cauchy_zero_real_pos hmu (hnullM k) (hc k) ht (hzero k)
  refine ⟨(dslope (resolventTransform mu) (c k:ℂ) (t:ℂ)).re*P,mul_pos hQpos hP,?_⟩
  rw [hactual,hreal]
  simp only [mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,sub_self,
    zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem node_eq_of_positive_gap_factorizations {f : ℝ→ℝ} {a b x y : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc a b)
    (hxf : ∀t∈Ioo a b,∃A : ℝ,0<A ∧ f t=(t-x)*A)
    (hyf : ∀t∈Ioo a b,∃A : ℝ,0<A ∧ f t=(t-y)*A) : x=y := by
  have hnot (u v : ℝ) (hu : u∈Icc a b) (hv : v∈Icc a b)
      (huf : ∀t∈Ioo a b,∃A : ℝ,0<A ∧ f t=(t-u)*A)
      (hvf : ∀t∈Ioo a b,∃A : ℝ,0<A ∧ f t=(t-v)*A) : ¬u<v := by
    intro huv
    let t : ℝ := (u+v)/2
    have ht : t∈Ioo a b := by dsimp only [t];constructor <;> linarith [hu.1,hv.2]
    obtain ⟨A,hA,hAt⟩ := huf t ht
    obtain ⟨B,hB,hBt⟩ := hvf t ht
    have hpos : 0<f t := by rw [hAt];apply mul_pos _ hA;dsimp only [t];linarith
    have hneg : f t<0 := by rw [hBt];apply mul_neg_of_neg_of_pos _ hB;dsimp only [t];linarith
    exact (not_lt_of_ge hpos.le) hneg
  exact le_antisymm (le_of_not_gt (hnot y x hy hx hyf hxf))
    (le_of_not_gt (hnot x y hx hy hxf hyf))

theorem nodes_eq_of_same_cauchy_divisor_products
    {mu nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu] (hmu : mu≠0)
    {a b c x y : ℕ→ℝ} (hnullM : ∀j,mu (Ioo (a j) (b j))=0)
    (hnullN : ∀j,nu (Ioo (a j) (b j))=0)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hy : ∀j,y j∈Icc (a j) (b j)) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hsx : Summable (fun j => |c j-x j|)) (hsy : Summable (fun j => |c j-y j|))
    (hrepx : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z)
    (hrepy : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(y j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z) : x=y := by
  funext k
  apply node_eq_of_positive_gap_factorizations (hx k) (hy k)
  · intro t ht
    exact real_cauchy_divisor_gap_factorization hmu hnullM hnullN hdisj hc hx hzero hsx hrepx k ht
  · intro t ht
    exact real_cauchy_divisor_gap_factorization hmu hnullM hnullN hdisj hc hy hzero hsy hrepy k ht

theorem nodes_eq_of_supported_cauchy_divisor_products
    {mu nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu] (hmu : mu≠0)
    {K : Set ℝ} (hsM : mu Kᶜ=0) (hsN : nu Kᶜ=0)
    {a b c x y : ℕ→ℝ} (hgap : ∀j,Disjoint K (Ioo (a j) (b j)))
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hy : ∀j,y j∈Icc (a j) (b j)) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hsx : Summable (fun j => |c j-x j|)) (hsy : Summable (fun j => |c j-y j|))
    (hrepx : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z)
    (hrepy : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(y j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z) : x=y := by
  have hsub (j : ℕ) : Ioo (a j) (b j)⊆Kᶜ := fun t ht hK =>
    Set.disjoint_left.mp (hgap j) hK ht
  exact nodes_eq_of_same_cauchy_divisor_products hmu
    (fun j => measure_mono_null (hsub j) hsM) (fun j => measure_mono_null (hsub j) hsN)
    hdisj hc hx hy hzero hsx hsy hrepx hrepy

#print axioms real_cauchy_divisor_gap_factorization
#print axioms node_eq_of_positive_gap_factorizations
#print axioms nodes_eq_of_same_cauchy_divisor_products
#print axioms nodes_eq_of_supported_cauchy_divisor_products

end Cantor.InverseSpectral.DirectCauchy
