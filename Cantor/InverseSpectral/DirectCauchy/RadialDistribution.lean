module

public import Cantor.InverseSpectral.DirectCauchy.RadialLift

/-! # Actual distributional Hardy maximal transfer on a homogeneous carrier

Every bad radial point has a genuine averaging interval containing a
fixed fraction of bad boundary-cone points. The canonical proved Vitali
covering inequality then controls the full radial superlevel measure.
All harmonic lifting and density inputs are discharged internally from
the actual compact homogeneous carrier; no maximal comparison is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set InnerProductSpace TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_radial_distribution_transfer :
    ∃C : ℝ,1≤C ∧ ∀(K : Set ℝ),IsClosed K → K⊆Icc (0:ℝ) 1 → 0∈K →
      ∀kappa : ℝ,0<kappa →
      (∀t∈K,∀r : ℝ,0<r → r≤1 →
        ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r))) → ∀u : ℂ→ℝ,
      HarmonicOnNhd u (realCarrier K)ᶜ → (∀z∈(realCarrier K)ᶜ,0≤u z) →
      ∀lambda : ℝ≥0∞,
        ENNReal.ofReal (kappa/8)*volume (Icc (-1:ℝ) 2∩
          {x | ENNReal.ofReal C*lambda<radialMaximal u x})≤
          4*volume (K∩{t | lambda<coneMaximal u t}) := by
  obtain ⟨C,hC,hLift⟩ := exists_uniform_radial_harmonic_lift
  refine ⟨C,hC,?_⟩
  intro K hK hK01 h0 kappa hk hden u hu hn lambda
  let T : Set ℝ := K∩{t | lambda<coneMaximal u t}
  have hTm : MeasurableSet T := hK.measurableSet.inter
    ((measurable_coneMaximal u) measurableSet_Ioi)
  let g : ℝ→ℝ≥0∞ := T.indicator (fun _ => 1)
  have hballs : ∀x∈Icc (-1:ℝ) 2∩{x | ENNReal.ofReal C*lambda<radialMaximal u x},
      ∃r∈Ioc (0:ℝ) 4,ENNReal.ofReal (kappa/8)*volume (ball x r)≤
        ∫⁻t in ball x r,g t := by
    intro x hx
    obtain ⟨y,hy,hbad⟩ := lt_radialMaximal_iff.mp hx.2
    obtain ⟨Y,hY,hnear,hvalue⟩ := hLift K hK ⟨0,h0⟩ u hu hn x y hy
    have hbadY : lambda<ENNReal.ofReal (u ((x:ℂ)+(Y:ℂ)*I)) := by
      by_contra hnot
      have hmul : ENNReal.ofReal C*ENNReal.ofReal (u ((x:ℂ)+(Y:ℂ)*I))≤ENNReal.ofReal C*lambda := by
        gcongr
        exact le_of_not_gt hnot
      have hvalENN := ENNReal.ofReal_le_ofReal hvalue
      rw [ENNReal.ofReal_mul (by linarith : 0≤C)] at hvalENN
      exact not_lt_of_ge (hvalENN.trans hmul) hbad
    obtain ⟨r,hr,hmass⟩ := exists_uniform_cone_mass_interval hK01 h0 hk hden hx.1 hY hnear
    refine ⟨r,hr,hmass.trans ?_⟩
    have hsub : K∩ball x r∩ball x Y⊆T∩ball x r := by
      rintro t ⟨⟨htK,htr⟩,htY⟩
      have hdist : |x-t|<Y := by
        simpa only [Metric.mem_ball,Real.dist_eq,abs_sub_comm] using htY
      have hcone : lambda<coneMaximal u t := hbadY.trans_le
        (le_coneMaximal (z:=(x:ℂ)+(Y:ℂ)*I) (by simpa using hY) (by simpa using hdist))
      exact ⟨⟨htK,hcone⟩,htr⟩
    have hint : (∫⁻t in ball x r,g t)=volume (T∩ball x r) := by
      dsimp only [g]
      rw [lintegral_indicator hTm,lintegral_one,Measure.restrict_apply_univ,Measure.restrict_apply hTm]
    rw [hint]
    exact measure_mono hsub
  have hV := mul_measure_le_of_forall_exists_ball (μ:=volume) hballs
  have hint : (∫⁻t,g t)=volume T := by
    dsimp only [g]
    exact lintegral_indicator_one hTm
  rw [hint] at hV
  simpa only [Module.finrank_self,pow_one,T] using hV

#print axioms exists_radial_distribution_transfer

end Cantor.InverseSpectral.DirectCauchy
