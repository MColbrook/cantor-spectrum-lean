module

public import Cantor.InverseSpectral.Comb.Symmetric.EndpointSqueeze
public import Cantor.InverseSpectral.Comb.Symmetric.CorrectedPrefixLimit

/-! # Exact retained slit geometry derives actual physical endpoint limits

Actual finite half-gap preimages are chosen at the true height of each
original half-gap point. The proved inverse convergence makes them true
side approximations. The endpoint squeeze theorem then proves both
physical endpoint limits, with no supplied endpoint or Martin limit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem corrected_prefix_domain_cover (Q : Comb.Data ℕ)
    (labels : ∀n,Fin n≃Fin n) (D : ∀n,FiniteGapData n)
    (hbase : ∀n (i : Fin n),(D n).finiteSlitBase i=Q.position ((labels n).symm i).val)
    (hheight : ∀n (i : Fin n),(D n).finiteSlitHeight i=Q.height ((labels n).symm i).val)
    (n : ℕ) : Q.domain⊆(D n).finiteCombData.domain := by
  intro z hz
  have hs := corrected_prefix_symmetric_cover Q labels D hbase hheight n
    ((Q.symmetricDomain_positive_iff hz.1).mpr hz)
  exact ((D n).finiteCombData.symmetricDomain_positive_iff hz.1).mp hs

theorem tendsto_endpoints_of_exact_retained_slit {J : Type*} [Countable J]
    (Q : Comb.Data J) {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n))
    (i : ∀n,Fin (k n)) (j : J) {A : ℂ → ℂ} {a b c G : ℝ}
    (hac : a<c) (hcb : c<b)
    (hbase : ∀n,(D n).finiteSlitBase (i n)=Q.position j)
    (hheight : ∀n,(D n).finiteSlitHeight (i n)=Q.height j)
    (hcover : ∀n,Q.domain⊆(D n).finiteCombData.domain)
    (hG : ∀n,(∑l : Fin (k n),((D n).right l-(D n).left l))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {w : ℂ|0≤w.im})
    (hApos : ∀w∈upperHalfPlaneSet,0<(A w).im)
    (hAb : BijOn A upperHalfPlaneSet Q.domain)
    (hfiber : ∀x : ℝ,(A (x:ℂ)).re=Q.position j ↔ x∈Icc a b)
    (hleftHeight : ∀x∈Ioo a c,(A (x:ℂ)).im∈Ioo 0 (Q.height j))
    (hrightHeight : ∀x∈Ioo c b,(A (x:ℂ)).im∈Ioo 0 (Q.height j))
    (hleftSide : ∀x∈Ioo a c,Tendsto (invFunOn A upperHalfPlaneSet)
      (𝓝[{w : ℂ|w.re<Q.position j}] (A (x:ℂ))) (𝓝 (x:ℂ)))
    (hrightSide : ∀x∈Ioo c b,Tendsto (invFunOn A upperHalfPlaneSet)
      (𝓝[{w : ℂ|Q.position j<w.re}] (A (x:ℂ))) (𝓝 (x:ℂ))) :
    Tendsto (fun n => ((D n).left (i n),(D n).right (i n))) atTop (𝓝 (a,b)) := by
  have hAim (x : ℝ) : 0≤(A (x:ℂ)).im := im_nonneg_on_closed_of_im_pos hAc hApos (x:ℂ) (by simp)
  have hvalue (x : ℝ) (hx : x∈Icc a b) :
      A (x:ℂ)=(Q.position j:ℂ)+((A (x:ℂ)).im:ℂ)*I := by
    apply Complex.ext
    · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
        Complex.ofReal_im,neg_zero,add_zero] using (hfiber x).mpr hx
    · simp
  apply tendsto_endpoints_of_actual_side_approximations D i hac hcb hconv hAc hAim hfiber hbase hG
  · intro x hx
    let t : ℝ := (A (x:ℂ)).im
    have ht := hleftHeight x hx
    have hpre (n : ℕ) : ∃v∈Ioo ((D n).left (i n)) ((D n).criticalRoot (i n)),
        (D n).finiteQuasimomentumExtension (v:ℂ)=(Q.position j:ℂ)+(t:ℂ)*I := by
      obtain ⟨v,hv,hvval⟩ := (D n).exists_left_half_gap_slit_preimage (i n) ht.1
        (by simpa only [hheight] using ht.2)
      exact ⟨v,hv,by simpa only [hbase] using hvval⟩
    choose v hv hvval using hpre
    refine ⟨v,fun n => (hv n).1.le,?_⟩
    apply tendsto_physical_slit_side_points Q D i j ht.1 ht.2 hbase hheight hcover hG hconv hAb
      (left:=true) (x:=x) (v:=v)
    · have h := hleftSide x hx
      rw [hvalue x ⟨hx.1.le,hx.2.le.trans hcb.le⟩] at h
      exact h
    · simpa only [ite_true] using hv
    · exact hvval
  · intro x hx
    let t : ℝ := (A (x:ℂ)).im
    have ht := hrightHeight x hx
    have hpre (n : ℕ) : ∃v∈Ioo ((D n).criticalRoot (i n)) ((D n).right (i n)),
        (D n).finiteQuasimomentumExtension (v:ℂ)=(Q.position j:ℂ)+(t:ℂ)*I := by
      obtain ⟨v,hv,hvval⟩ := (D n).exists_right_half_gap_slit_preimage (i n) ht.1
        (by simpa only [hheight] using ht.2)
      exact ⟨v,hv,by simpa only [hbase] using hvval⟩
    choose v hv hvval using hpre
    refine ⟨v,fun n => (hv n).2.le,?_⟩
    apply tendsto_physical_slit_side_points Q D i j ht.1 ht.2 hbase hheight hcover hG hconv hAb
      (left:=false) (x:=x) (v:=v)
    · have h := hrightSide x hx
      rw [hvalue x ⟨hac.le.trans hx.1.le,hx.2.le⟩] at h
      exact h
    · simpa only [Bool.false_eq_true,ite_false] using hv
    · exact hvval

#print axioms corrected_prefix_domain_cover
#print axioms tendsto_endpoints_of_exact_retained_slit

end Cantor.InverseSpectral.Comb
