module

public import Cantor.InverseSpectral.Realization.FiniteTracePotential

/-! # Arbitrary continuous observables of the constructed Abel torus

Every continuous angular observable with the actual period lattice descends
to the genuine finite torus. Its physical orbit is Bohr almost periodic.
Uniform almost periods also transport an order bound from a half-line to
the whole line; this is used for the genuine Weyl coefficients.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open scoped BigOperators BoundedContinuousFunction

theorem bohr_nonneg_of_left {f : ℝ →ᵇ ℝ} (hf : Cantor.BohrAlmostPeriodic f)
    (hleft : ∀x : ℝ, x≤0 → 0≤f x) (x : ℝ) : 0≤f x := by
  by_contra hx
  have hneg : f x<0 := lt_of_not_ge hx
  obtain ⟨R,hR,hperiod⟩ := hf (-f x/2) (by linarith)
  obtain ⟨tau,htau,hsmall⟩ := hperiod (-x-R-1)
  rw [Real.dist_eq] at htau
  have hupper : tau-(-x-R-1)≤R := (abs_le.mp htau).2
  have hn := BoundedContinuousFunction.norm_coe_le_norm (Cantor.bcfTranslate tau f-f) x
  have habs : |f (x+tau)-f x| < -f x/2 := by
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hn) hsmall
  have hnonneg := hleft (x+tau) (by linarith)
  have hle := le_abs_self (f (x+tau)-f x)
  linarith

theorem bohr_nonpos_of_right {f : ℝ →ᵇ ℝ} (hf : Cantor.BohrAlmostPeriodic f)
    (hright : ∀x : ℝ, 0≤x → f x≤0) (x : ℝ) : f x≤0 := by
  by_contra hx
  have hpos : 0<f x := lt_of_not_ge hx
  obtain ⟨R,hR,hperiod⟩ := hf (f x/2) (by linarith)
  obtain ⟨tau,htau,hsmall⟩ := hperiod (-x+R+1)
  rw [Real.dist_eq] at htau
  have hlower : -R≤tau-(-x+R+1) := (abs_le.mp htau).1
  have hn := BoundedContinuousFunction.norm_coe_le_norm (Cantor.bcfTranslate tau f-f) x
  have habs : |f (x+tau)-f x| < f x/2 := by
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hn) hsmall
  have hnonpos := hright (x+tau) (by linarith)
  have hle := neg_abs_le (f (x+tau)-f x)
  linarith

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def periodObservable (f : C((Fin N → ℝ),ℝ)) : C((Fin N → ℝ),ℝ) :=
  ⟨fun x => f (D.abelHomeomorph.symm (D.periodEquiv x)),
    f.continuous.comp (D.abelHomeomorph.symm.continuous.comp D.periodEquiv.continuous)⟩

theorem periodObservable_add_int (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta)
    (x : Fin N → ℝ) (n : Fin N → ℤ) :
    D.periodObservable f (x+(fun j => (n j : ℝ)))=D.periodObservable f x := by
  change f (D.abelHomeomorph.symm (D.periodEquiv (x+(fun j => (n j : ℝ)))))=_
  rw [map_add]
  change f (D.abelHomeomorph.symm (D.periodEquiv x+D.periodVector n))=_
  rw [D.abelInverse_add_periodVector,hper]
  rfl

def observableOnTorus (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta) : C(FiniteTorus N,ℝ) :=
  descendIntegerPeriodic (D.periodObservable f) (D.periodObservable_add_int f hper)

theorem observableOnTorus_projection (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta) (x : Fin N → ℝ) :
    D.observableOnTorus f hper (torusProjection x)=f (D.abelHomeomorph.symm (D.periodEquiv x)) :=
  descendIntegerPeriodic_projection _ _ x

def abelObservable (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta)
    (direction : Fin N → ℝ) : ℝ →ᵇ ℝ :=
  compactFlowPotential (finiteTorusFlow (D.periodEquiv.symm direction))
    (continuous_finiteTorusFlow _) (BoundedContinuousFunction.mkOfCompact (D.observableOnTorus f hper))

theorem abelObservable_apply (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta)
    (direction : Fin N → ℝ) (x : ℝ) :
    D.abelObservable f hper direction x=f (D.abelHomeomorph.symm (x • direction)) := by
  change D.observableOnTorus f hper
    (torusProjection (fun j => (D.periodEquiv.symm direction) j*x))=_
  rw [D.observableOnTorus_projection]
  have heq : (fun j => (D.periodEquiv.symm direction) j*x)=x • D.periodEquiv.symm direction := by
    ext j
    simp [smul_eq_mul,mul_comm]
  rw [heq,map_smul,D.periodEquiv.apply_symm_apply]

theorem bohrAlmostPeriodic_abelObservable (f : C((Fin N → ℝ),ℝ))
    (hper : ∀theta n, f (theta+D.anglePeriod n)=f theta)
    (direction : Fin N → ℝ) : Cantor.BohrAlmostPeriodic (D.abelObservable f hper direction) :=
  bohrAlmostPeriodic_finiteTorusFlow _ _

#print axioms periodObservable_add_int
#print axioms observableOnTorus_projection
#print axioms abelObservable_apply
#print axioms bohrAlmostPeriodic_abelObservable

end FiniteGapData

#print axioms bohr_nonneg_of_left
#print axioms bohr_nonpos_of_right

end Cantor.InverseSpectral.Realization
