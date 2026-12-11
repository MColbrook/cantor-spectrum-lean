module

public import Cantor.InverseSpectral.DirectCauchy.ConeMass
public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-! # Genuine radial and nontangential maximal functions

These are actual suprema of values on the vertical rays and open cones.
Their superlevel sets and measurability are proved, rather than included
as fields of a Hardy-space interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set UpperHalfPlane
open scoped Topology ENNReal

def coneMaximal (u : ℂ→ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆z : ℂ,⨆(_ : 0<z.im ∧ |z.re-t|<z.im),ENNReal.ofReal (u z)

def radialMaximal (u : ℂ→ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆y : ℝ,⨆(_ : 0<y),ENNReal.ofReal (u ((x:ℂ)+(y:ℂ)*I))

theorem le_coneMaximal {u : ℂ→ℝ} {z : ℂ} {t : ℝ}
    (hz : 0<z.im) (hcone : |z.re-t|<z.im) :
    ENNReal.ofReal (u z)≤coneMaximal u t :=
  le_iSup_of_le z (le_iSup_of_le ⟨hz,hcone⟩ le_rfl)

theorem lt_coneMaximal_iff {u : ℂ→ℝ} {t : ℝ} {lambda : ℝ≥0∞} :
    lambda<coneMaximal u t ↔∃z : ℂ,0<z.im ∧ |z.re-t|<z.im ∧ lambda<ENNReal.ofReal (u z) := by
  simp only [coneMaximal,lt_iSup_iff]
  constructor
  · rintro ⟨z,⟨hz,hcone⟩,hl⟩
    exact ⟨z,hz,hcone,hl⟩
  · rintro ⟨z,hz,hcone,hl⟩
    exact ⟨z,⟨hz,hcone⟩,hl⟩

theorem lt_radialMaximal_iff {u : ℂ→ℝ} {x : ℝ} {lambda : ℝ≥0∞} :
    lambda<radialMaximal u x ↔∃y : ℝ,0<y ∧
      lambda<ENNReal.ofReal (u ((x:ℂ)+(y:ℂ)*I)) := by
  simp only [radialMaximal,lt_iSup_iff]
  constructor
  · rintro ⟨y,hy,hl⟩;exact ⟨y,hy,hl⟩
  · rintro ⟨y,hy,hl⟩;exact ⟨y,hy,hl⟩

theorem lowerSemicontinuous_coneMaximal (u : ℂ→ℝ) :
    LowerSemicontinuous (coneMaximal u) := by
  intro t lambda hl
  obtain ⟨z,hz,hcone,hval⟩ := lt_coneMaximal_iff.mp hl
  have hop : IsOpen {s : ℝ | |z.re-s|<z.im} :=
    isOpen_lt ((continuous_const.sub continuous_id).abs) continuous_const
  filter_upwards [hop.mem_nhds hcone] with s hs
  exact lt_coneMaximal_iff.mpr ⟨z,hz,hs,hval⟩

theorem lowerSemicontinuous_radialMaximal {u : ℂ→ℝ}
    (hu : ContinuousOn u upperHalfPlaneSet) : LowerSemicontinuous (radialMaximal u) := by
  intro x lambda hl
  obtain ⟨y,hy,hval⟩ := lt_radialMaximal_iff.mp hl
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal (u ((t:ℂ)+(y:ℂ)*I))) := by
    apply ENNReal.continuous_ofReal.comp
    exact hu.comp_continuous (by fun_prop) (by intro t;change 0<((t:ℂ)+(y:ℂ)*I).im;simpa using hy)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hval)] with t ht
  exact lt_radialMaximal_iff.mpr ⟨y,hy,ht⟩

theorem measurable_coneMaximal (u : ℂ→ℝ) : Measurable (coneMaximal u) :=
  (lowerSemicontinuous_coneMaximal u).measurable

theorem measurable_radialMaximal {u : ℂ→ℝ}
    (hu : ContinuousOn u upperHalfPlaneSet) : Measurable (radialMaximal u) :=
  (lowerSemicontinuous_radialMaximal hu).measurable

#print axioms le_coneMaximal
#print axioms lt_coneMaximal_iff
#print axioms lt_radialMaximal_iff
#print axioms lowerSemicontinuous_coneMaximal
#print axioms lowerSemicontinuous_radialMaximal
#print axioms measurable_coneMaximal
#print axioms measurable_radialMaximal

end Cantor.InverseSpectral.DirectCauchy
