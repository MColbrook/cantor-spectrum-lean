module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.ConeIntegral
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.GapHarnack
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.GapResolvent

/-! # The whole upper compact region is controlled by an actual cone datum

Closest-point geometry, genuine local harmonic mass, the actual
charge-free-gap Cauchy comparison, and gap Harnack cover both real gaps
and points above the carrier. The datum is transferred through actual
absolute continuity of point measures. This is a supporting implication;
its measure and cone inputs are discharged in the original-set assembly.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem upper_compact_cauchy_power_le_boundary_integral {K : Set ℝ}
    (hK : IsCompact K) (h0 : 0∈K)
    (hpositive : ∀f : C(K,ℝ),(∀x,0≤f x) →
      ∃W : BoundedDirichletInfinityWitness K f,∀z,0≤W.extension z)
    {eta : ℝ} (heta : 0<eta)
    (hvol : ∀c∈K,∀r : ℝ,0<r → r≤2 → eta*r≤volume.real (K∩ball c r))
    (rho : Measure ℝ) [IsFiniteMeasure rho] (hrho : ∀ᵐt∂rho,t∈K)
    (mu : ℂ→Measure K) (nu : Measure K)
    (hmu : ∀z,IsHarmonicMeasureAtPoint K z (mu z))
    (hac : ∀z∈(realCarrier K)ᶜ,mu z≪nu)
    {g : K→ℝ} (hg0 : ∀t,0≤g t)
    (hgi : ∀z∈(realCarrier K)ᶜ,Integrable g (mu z))
    (hH : HarmonicOnNhd (boundaryHarmonicIntegral mu g) (realCarrier K)ᶜ)
    {beta : ℝ} (hbeta : 0<beta)
    (hcone : ∀ᵐt∂nu,∀z : ℂ,0<z.im → z.im≤2 → |z.re-t.val|≤3*z.im →
      ‖resolventTransform rho z‖^beta≤g t) :
    ∃D : ℝ,0<D ∧ ∀p∈(realCarrier K)ᶜ,0≤p.im → ‖p‖≤2 →
      ‖resolventTransform rho p‖^beta≤D*boundaryHarmonicIntegral mu g p := by
  obtain ⟨C,hC,hHarnack⟩ := exists_uniform_gap_vertical_harnack
  let a : ℝ := eta/(5*Real.pi)
  have ha : 0<a := div_pos heta (by positivity)
  let B : ℝ := (3:ℝ)^beta*C
  have hB : 0<B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (zero_lt_one.trans_le hC)
  have hB1 : 1≤B := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) hbeta.le) hC
  have hH0 (z : ℂ) : 0≤boundaryHarmonicIntegral mu g z := integral_nonneg hg0
  refine ⟨B/a,div_pos hB ha,?_⟩
  intro p hp hyp hpn
  let x : ℝ := p.re
  let y : ℝ := p.im
  have hxy : (x:ℂ)+(y:ℂ)*I=p := Complex.re_add_im p
  have hx : |x|≤2 := (Complex.abs_re_le_norm p).trans hpn
  obtain ⟨c,hc,hd2,hmin⟩ := exists_closest_unit_carrier_point hK h0 hx
  let d : ℝ := |x-c|
  have hd0 : 0≤d := abs_nonneg _
  have hy2 : y≤2 := (Complex.im_le_norm p).trans hpn
  have hsep : ∀t∈K,d≤|t-x| := hmin
  have hnear (r : ℝ) (hr : 0<r) (hr2 : r≤2) (hcr : |x-c|≤r) :
      a*‖resolventTransform rho ((x:ℂ)+(r:ℂ)*I)‖^beta≤
        boundaryHarmonicIntegral mu g ((x:ℂ)+(r:ℂ)*I) := by
    have hpr : (x:ℂ)+(r:ℂ)*I∈(realCarrier K)ᶜ := by
      intro hcar
      have him : 0<((x:ℂ)+(r:ℂ)*I).im := by simpa using hr
      exact him.ne' hcar.1
    exact cauchy_power_boundary_integral_lower hK.measurableSet hpositive rho hr hr2 hcr
      (hvol c hc r hr hr2) (mu _) (hmu _) (hgi _ hpr) hg0 ((hac _ hpr).ae_le hcone)
  have hscaled : a*‖resolventTransform rho p‖^beta≤B*boundaryHarmonicIntegral mu g p := by
    by_cases hdy : d≤y
    · have hypos : 0<y := by
        by_contra hn
        have hyzero : y=0 := le_antisymm (le_of_not_gt hn) hyp
        have hdzero : d=0 := le_antisymm (hyzero ▸ hdy) hd0
        have hxc : x=c := sub_eq_zero.mp (abs_eq_zero.mp hdzero)
        apply hp
        refine ⟨hyzero,?_⟩
        change x∈K
        rw [hxc]
        exact hc
      have ht := hnear y hypos hy2 hdy
      rw [hxy] at ht
      exact ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB1 (hH0 p))
    · have hyd : y≤d := (lt_of_not_ge hdy).le
      have hd : 0<d := lt_of_le_of_lt hyp (lt_of_not_ge hdy)
      have htop := hnear d hd hd2 le_rfl
      have hres := norm_cauchy_transform_gap_vertical_le rho hd
        (hrho.mono (fun t ht => hsep t ht)) hyp hyd
      rw [hxy] at hres
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hres hbeta.le
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hpow
      have hh := hHarnack K (boundaryHarmonicIntegral mu g) hH (fun z hz => hH0 z)
        x d y hd hsep hyp hyd
      rw [hxy] at hh
      have h1 := mul_le_mul_of_nonneg_left hpow ha.le
      have h2 := mul_le_mul_of_nonneg_left htop (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) beta)
      have h3 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) beta)
      dsimp only [B]
      nlinarith
  have hdiv : ‖resolventTransform rho p‖^beta≤
      (B*boundaryHarmonicIntegral mu g p)/a :=
    (le_div_iff₀ ha).mpr (by nlinarith [hscaled])
  simpa only [div_mul_eq_mul_div] using hdiv

#print axioms upper_compact_cauchy_power_le_boundary_integral

end Cantor.InverseSpectral.DirectCauchy
