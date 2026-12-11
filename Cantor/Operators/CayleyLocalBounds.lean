module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith

/-!
# Actual uniform coefficient bounds away from the Cayley pole

All radii in [0,1] and every circle point a fixed positive distance from 1
form a compact parameter set. The Cayley denominator is proved nonzero on
this entire set. Therefore every actual continuous entire coefficient is
uniformly bounded after Cayley substitution on the selected arc.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Set

def cayleyFromDisk (w : ℂ) : ℂ := Complex.I*(1+w)/(1-w)

def cayleyArc (delta : ℝ) : Set Circle := {z | delta < dist z 1}

theorem isOpen_cayleyArc (delta : ℝ) : IsOpen (cayleyArc delta) :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const)

theorem radial_ne_one_of_circle_away {r delta : ℝ} (hr : 0 ≤ r)
    (hdelta : 0 < delta) (z : Circle) (hz : delta ≤ dist z 1) :
    (r:ℂ)*z ≠ 1 := by
  intro heq
  have hr1 : r=1 := by
    have hn := congrArg norm heq
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Circle.norm_coe,
      mul_one,norm_one] using hn
  have hz1 : z=(1:Circle) := by
    apply Subtype.ext
    simpa [hr1] using heq
  have hbad : delta ≤ 0 := by simpa only [hz1,dist_self] using hz
  linarith

/-- Uniform bounds for actual continuous coefficients after Cayley
substitution, including the boundary radii 0 and 1 away from the pole. -/
theorem exists_bound_cayley_radial_coefficient {a : ℂ → ℂ} (ha : Continuous a)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc (0:ℝ) 1, ∀ z : Circle,
      delta ≤ dist z 1 → ‖a (cayleyFromDisk ((r:ℂ)*z))‖ ≤ M := by
  let D : Set (ℝ×Circle) := Icc (0:ℝ) 1 ×ˢ {z : Circle | delta ≤ dist z 1}
  have hClosed : IsClosed {z : Circle | delta ≤ dist z 1} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hD : IsCompact D := isCompact_Icc.prod hClosed.isCompact
  have hw : Continuous (fun p : ℝ×Circle => (p.1:ℂ)*(p.2:ℂ)) := by fun_prop
  have hcont : ContinuousOn (fun p : ℝ×Circle => a (cayleyFromDisk ((p.1:ℂ)*p.2))) D := by
    apply ha.comp_continuousOn
    apply ((continuous_const.mul (continuous_const.add hw)).continuousOn).div
      (continuous_const.sub hw).continuousOn
    intro p hp
    apply sub_ne_zero.mpr
    exact (radial_ne_one_of_circle_away hp.1.1 hdelta p.2 hp.2).symm
  have hImage := hD.image_of_continuousOn hcont
  obtain ⟨M,hMpos,hM⟩ := hImage.isBounded.exists_pos_norm_le
  refine ⟨M,hMpos,fun r hr z hz => ?_⟩
  exact hM _ ⟨(r,z),⟨hr,hz⟩,rfl⟩

theorem iUnion_cayleyArc_reciprocal :
    (⋃ n : ℕ, cayleyArc (1/((n:ℝ)+1))) = ({1}:Set Circle)ᶜ := by
  ext z
  simp only [mem_iUnion,cayleyArc,mem_ofPred_eq,mem_compl_iff,mem_singleton_iff]
  constructor
  · rintro ⟨n,hn⟩ hz
    have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    simp only [hz,dist_self] at hn
    linarith
  · intro hz
    have hd : 0 < dist z 1 := dist_pos.mpr hz
    obtain ⟨n,hn⟩ := exists_nat_gt (1/dist z 1)
    refine ⟨n,(div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr ?_⟩
    have hprod := mul_lt_mul_of_pos_left hn hd
    have hcancel : dist z 1*(1/dist z 1)=1 := by field_simp
    rw [hcancel] at hprod
    nlinarith

end Cantor.Operators

#print axioms Cantor.Operators.isOpen_cayleyArc
#print axioms Cantor.Operators.radial_ne_one_of_circle_away
#print axioms Cantor.Operators.exists_bound_cayley_radial_coefficient
#print axioms Cantor.Operators.iUnion_cayleyArc_reciprocal
