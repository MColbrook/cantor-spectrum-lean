module

public import Cantor.InverseSpectral.DirectCauchy.AnnularCarleson
public import Cantor.InverseSpectral.DirectCauchy.GreenCutoffFormula
public import TauCeti.Analysis.Complex.ReImTopology

/-! # A genuine local Denjoy Green annulus comparison

The paired actual Green function is symmetric and harmonic away from its
two inner poles. All boundary continuity and zero-carrier hypotheses of
the proved annular comparison are discharged using actual Perron barriers.
Green reciprocity then puts the two reference poles in the first variable.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

def denjoyBallDomain (K : Set ℝ) (hK : IsClosed K) (R : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨ball 0 R \ realCarrier K,isOpen_ball.sdiff (isClosed_realCarrier hK)⟩

theorem closure_denjoyBallDomain (K : Set ℝ) (hK : IsClosed K) {R : ℝ} (hR : 0 < R) :
    closure (denjoyBallDomain K hK R : Set ℂ)=closedBall (0 : ℂ) R := by
  apply le_antisymm
  · exact (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  · have hd : ball (0 : ℂ) R ⊆ closure (denjoyBallDomain K hK R : Set ℂ) := by
      apply (Complex.dense_setOf_im_ne_zero.open_subset_closure_inter isOpen_ball).trans
      apply closure_mono
      intro z hz
      exact ⟨hz.1,fun h => hz.2 h.1⟩
    rw [← closure_ball (0 : ℂ) hR.ne']
    exact closure_minimal hd isClosed_closure

theorem continuousOn_perronGreen_regular_domain {Ω : TopologicalSpace.Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ ∈ frontier (Ω : Set ℂ), ∃w : ℂ → ℝ, IsBarrier (Ω : Set ℂ) ξ w)
    {p : ℂ} (hp : p ∈ Ω) :
    ContinuousOn (perronGreen Ω p) (closure (Ω : Set ℂ) \ {p}) := by
  have hP := continuousOn_perronSolution Ω.isOpen hb hreg
    (continuousOn_poleLog_frontier Ω.isOpen hp)
  intro z hz
  exact (hP z hz.1).mono diff_subset |>.sub
    ((continuousAt_poleLog (show z ≠ p from hz.2)).continuousWithinAt)

theorem exists_uniform_denjoy_green_annulus_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∀p ∈ denjoyBallDomain K hK 8, ‖p‖ ≤ (1/8 : ℝ) →
      ∀t : ℂ, 1 ≤ ‖t‖ → ‖t‖ ≤ 2 →
        perronGreen (denjoyBallDomain K hK 8) p t ≤ C*
          (perronGreen (denjoyBallDomain K hK 8) (2*I) p +
            perronGreen (denjoyBallDomain K hK 8) (-2*I) p) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_denjoy_annular_comparison
  refine ⟨C,hC,?_⟩
  intro K hK hreg p hp hpn
  let Ω := denjoyBallDomain K hK 8
  let g : ℂ → ℝ := perronGreen Ω p
  let u : ℂ → ℝ := fun z => g z+g (conj z)
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hcl : closure (Ω : Set ℂ)=closedBall (0 : ℂ) 8 :=
    closure_denjoyBallDomain K hK (by norm_num)
  have hclosed (z : ℂ) (hlo : (1/4 : ℝ) ≤ ‖z‖) (hhi : ‖z‖ ≤ 4) :
      z ∈ closure (Ω : Set ℂ) \ {p} := by
    refine ⟨?_,?_⟩
    · rw [hcl,mem_closedBall_zero_iff]; linarith
    · intro heq
      change z=p at heq
      rw [heq] at hlo
      linarith
  have hconjCarrier (z : ℂ) : conj z ∈ realCarrier K ↔ z ∈ realCarrier K := by
    change (conj z).im=0 ∧ (conj z).re ∈ K ↔ z.im=0 ∧ z.re ∈ K
    simp only [Complex.conj_im,Complex.conj_re,neg_eq_zero]
  have hgc := continuousOn_perronGreen_regular_domain hb hreg hp
  have huc : ContinuousOn u {z : ℂ | (1/4 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 4} := by
    have hg : ContinuousOn g {z : ℂ | (1/4 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 4} :=
      hgc.mono (fun z hz => hclosed z hz.1 hz.2)
    exact hg.add (hg.comp Complex.continuous_conj.continuousOn (fun z hz => by simpa using hz))
  have hgh (z : ℂ) (hz : z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} \ realCarrier K) :
      HarmonicAt g z := by
    apply harmonicOnNhd_perronGreen Ω.isOpen hb hp
    exact ⟨⟨mem_ball_zero_iff.mpr (by linarith [hz.1.2]),hz.2⟩,
      (hclosed z hz.1.1.le hz.1.2.le).2⟩
  have huh : HarmonicOnNhd u ({z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} \ realCarrier K) := by
    intro z hz
    have hcz : conj z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} \ realCarrier K :=
      ⟨by simpa using hz.1,fun hc => hz.2 ((hconjCarrier z).mp hc)⟩
    have hc : HarmonicAt (fun z => g (conj z)) z := by
      simpa only [Function.comp_def,Complex.conjLIE_apply] using!
        (harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).mpr (hgh (conj z) hcz)
    exact (hgh z hz).add hc
  have hgn (z : ℂ) (hlo : (1/4 : ℝ) ≤ ‖z‖) (hhi : ‖z‖ ≤ 4) : 0 ≤ g z :=
    perronGreen_nonneg_of_mem_closure Ω.isOpen hb hp (hclosed z hlo hhi).1 (hclosed z hlo hhi).2
  have hun (z : ℂ) (hlo : (1/4 : ℝ) ≤ ‖z‖) (hhi : ‖z‖ ≤ 4) : 0 ≤ u z :=
    add_nonneg (hgn z hlo hhi) (hgn (conj z) (by simpa using hlo) (by simpa using hhi))
  have hgz (z : ℂ) (hz : z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} ∩ realCarrier K) : g z=0 := by
    have hf : z ∈ frontier (Ω : Set ℂ) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨(hclosed z hz.1.1.le hz.1.2.le).1,fun hw => hw.2 hz.2⟩
    obtain ⟨w,hw⟩ := hreg z hf
    exact perronGreen_eq_zero_of_isBarrier Ω.isOpen hb hp hf hw
  have huz (z : ℂ) (hz : z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} ∩ realCarrier K) : u z=0 := by
    have hc : conj z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} ∩ realCarrier K :=
      ⟨by simpa using hz.1,(hconjCarrier z).mpr hz.2⟩
    change g z+g (conj z)=0
    rw [hgz z hz,hgz (conj z) hc,zero_add]
  have hus (z : ℂ) (_ : (1/4 : ℝ) ≤ ‖z‖) (_ : ‖z‖ ≤ 4) : u (conj z)=u z := by
    simp only [u,map_map,starRingEnd_self_apply,add_comm]
  have hq : (2 : ℂ)*I ∈ Ω := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]; norm_num [norm_mul]
    · intro h; have h0 := h.1; norm_num at h0
  have hq' : (-2 : ℂ)*I ∈ Ω := by
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]; norm_num [norm_mul]
    · intro h; have h0 := h.1; norm_num at h0
  intro t ht1 ht2
  have ht := hbound K hK u huh huc hun huz hus t ht1 ht2
  have hpos := hgn (conj t) (by simpa using (show (1/4 : ℝ) ≤ ‖t‖ from by linarith))
    (by simpa using (show ‖t‖ ≤ (4 : ℝ) from by linarith))
  have hleft : g t ≤ u t := by dsimp [u]; linarith
  have href : u (2*I)=perronGreen Ω (2*I) p+perronGreen Ω (-2*I) p := by
    dsimp only [u,g]
    have heq : conj ((2 : ℂ)*I)=(-2 : ℂ)*I := by apply Complex.ext <;> norm_num
    rw [heq,perronGreen_symm hb hreg hp hq,perronGreen_symm hb hreg hp hq']
  exact hleft.trans (by simpa only [href] using ht)

#print axioms closure_denjoyBallDomain
#print axioms continuousOn_perronGreen_regular_domain
#print axioms exists_uniform_denjoy_green_annulus_comparison

end Cantor.InverseSpectral.DirectCauchy
