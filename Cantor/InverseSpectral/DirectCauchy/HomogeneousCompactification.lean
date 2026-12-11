module

public import Cantor.InverseSpectral.DirectCauchy.NearZeroDensity

/-! # The original spectral hypotheses construct a genuine homogeneous compact carrier

The local Jacobian density and the proved density at the added point
at infinity combine into one uniform bound κ²/100. The actual compact
carrier contains zero and one and lies in [0,1], so its diameter is
exactly one and its Lebesgue measure is positive. These are precisely
the geometric inputs of the compact Denjoy Hardy theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include hE hmin hk hk1 hden

theorem compactSpectrum_density {t r : ℝ} (ht : t∈compactSpectrum E)
    (hr : 0<r) (hr1 : r≤1) :
    ENNReal.ofReal ((kappa^2/100)*r)≤
      volume (compactSpectrum E∩Ioo (t-r) (t+r)) := by
  have hzero := compactification_near_zero_density hE hmin hk hk1 hden hr hr1
  have hsource {t : ℝ} (ht0 : 0≤t) (htr : 2*t<r) :
      compactSpectrum E∩Ioo 0 (r/2)⊆compactSpectrum E∩Ioo (t-r) (t+r) := by
    rintro x ⟨hx,hxl,hxr⟩
    exact ⟨hx,by linarith,by linarith⟩
  rcases ht with rfl|⟨x,hx,rfl⟩
  · have hm := hzero.trans (measure_mono (hsource (t:=0) le_rfl (by linarith)))
    simpa only [div_mul_eq_mul_div] using hm
  · have htpos : 0<spectralCompactification x := spectralCompactification_pos (hmin.2 hx)
    by_cases hsmall : r≤2*spectralCompactification x
    · let d : ℝ := min r (spectralCompactification x)
      have hd : 0<d := lt_min hr htpos
      have hdt : d≤spectralCompactification x := min_le_right _ _
      have hdr : d≤r := min_le_left _ _
      have hrd : r/2≤d := le_min (by linarith) (by linarith)
      have hlocal := compactification_local_density hE hmin hk hden hx hd hdt
      have hcoef : (kappa^2/100)*r≤kappa*d/16 := by
        nlinarith [mul_le_mul_of_nonneg_left hrd hk.le,
          mul_le_mul_of_nonneg_right hk1 (mul_nonneg hk.le hr.le)]
      calc
        ENNReal.ofReal ((kappa^2/100)*r)≤ENNReal.ofReal (kappa*d/16) :=
          ENNReal.ofReal_le_ofReal hcoef
        _ ≤ _ := hlocal.trans (measure_mono (by
          rintro y ⟨hy,hyl,hyr⟩
          exact ⟨hy,by linarith,by linarith⟩))
    · have hm := hzero.trans (measure_mono (hsource htpos.le (lt_of_not_ge hsmall)))
      simpa only [div_mul_eq_mul_div] using hm

theorem compactSpectrum_measure_pos : 0<volume (compactSpectrum E) := by
  have hm := compactSpectrum_density hE hmin hk hk1 hden
    (compactSpectrum_endpoints hmin).1 (by norm_num : (0:ℝ)<1) le_rfl
  have hp : 0<ENNReal.ofReal ((kappa^2/100)*1) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact hp.trans_le (hm.trans (measure_mono inter_subset_left))

omit hk hk1 hden in
theorem compactSpectrum_diameter : Metric.diam (compactSpectrum E)=1 := by
  have hb := (isCompact_compactSpectrum hE hmin).isBounded
  have h01 := compactSpectrum_endpoints hmin
  have hlow : 1≤Metric.diam (compactSpectrum E) := by
    simpa using Metric.dist_le_diam_of_mem hb h01.1 h01.2
  have hhi : Metric.diam (compactSpectrum E)≤1 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num : (0:ℝ)≤1)
    intro x hx y hy
    have hxl := compactSpectrum_subset_unit_interval hmin hx
    have hyl := compactSpectrum_subset_unit_interval hmin hy
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hxl.1,hxl.2,hyl.1,hyl.2]
  exact le_antisymm hhi hlow

theorem exists_actual_homogeneous_compactification :
    ∃eta : ℝ,0<eta ∧ IsCompact (compactSpectrum E) ∧
      0<volume (compactSpectrum E) ∧ Metric.diam (compactSpectrum E)=1 ∧
      ∀t∈compactSpectrum E,∀r : ℝ,0<r → r≤Metric.diam (compactSpectrum E) →
        ENNReal.ofReal (eta*r)≤volume (compactSpectrum E∩Ioo (t-r) (t+r)) := by
  refine ⟨kappa^2/100,by positivity,isCompact_compactSpectrum hE hmin,
    compactSpectrum_measure_pos hE hmin hk hk1 hden,compactSpectrum_diameter hE hmin,?_⟩
  intro t ht r hr hrdiam
  rw [compactSpectrum_diameter hE hmin] at hrdiam
  exact compactSpectrum_density hE hmin hk hk1 hden ht hr hrdiam

#print axioms compactSpectrum_density
#print axioms compactSpectrum_measure_pos
#print axioms compactSpectrum_diameter
#print axioms exists_actual_homogeneous_compactification

end Cantor.InverseSpectral.DirectCauchy
