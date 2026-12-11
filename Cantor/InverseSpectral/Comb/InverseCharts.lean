module

public import Cantor.InverseSpectral.Comb.Exhaustion
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import all TauCeti.Analysis.Complex.Conformal.ExtremalFamily

/-! # Inverse charts for decreasing conformal domains

Every chart below is the actual inverse of a holomorphic bijection. Composing
with the first chart puts the inverse family in the unit disc. A Cauchy
estimate on a common interior ball prevents its Montel limits from collapsing.

Reuse: the inverse-function, Cauchy-estimate, Montel and Hurwitz proofs in
canonical Tau Ceti, commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0,
Apache-2.0, by the Tau Ceti contributors. In particular the final closedness
step reuses the proved internal lemma of Conformal/ExtremalFamily.lean.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Filter TauCeti
open scoped Topology

variable {U : ℕ→Set ℂ} {f : ℕ→ℂ→ℂ} {z0 : ℂ}

def inverseChart (U : Set ℂ) (f : ℂ→ℂ) : ℂ→ℂ := Function.invFunOn f U

theorem inverseChart_mapsTo {V : Set ℂ} {g : ℂ→ℂ}
    (hg : IsNormalizedRiemannMapOn g V z0) :
    MapsTo (inverseChart V g) (ball 0 1) V :=
  hg.surjOn.mapsTo_invFunOn

theorem inverseChart_differentiableOn {V : Set ℂ} {g : ℂ→ℂ}
    (hV : IsOpen V) (hg : IsNormalizedRiemannMapOn g V z0) :
    DifferentiableOn ℂ (inverseChart V g) (ball 0 1) :=
  (DifferentiableOn.invFunOn hg.differentiableOn hV hg.injOn).mono hg.surjOn

theorem inverseChart_zero {V : Set ℂ} {g : ℂ→ℂ}
    (hg : IsNormalizedRiemannMapOn g V z0) : inverseChart V g 0=z0 := by
  rw [← hg.map_base]
  exact hg.injOn.leftInvOn_invFunOn hg.base_mem

theorem inverseChart_deriv_mul {V : Set ℂ} {g : ℂ→ℂ}
    (hV : IsOpen V) (hg : IsNormalizedRiemannMapOn g V z0) :
    deriv g z0 * deriv (inverseChart V g) 0=1 := by
  have hzero : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hi := (inverseChart_differentiableOn hV hg 0 hzero).differentiableAt
    (isOpen_ball.mem_nhds hzero)
  have hg0 := (hg.differentiableOn z0 hg.base_mem).differentiableAt
    (hV.mem_nhds hg.base_mem)
  have ho : HasDerivAt g (deriv g z0) (inverseChart V g 0) := by
    simpa only [inverseChart_zero hg] using! hg0.hasDerivAt
  have hc := ho.comp 0 hi.hasDerivAt
  have heq : (g ∘ inverseChart V g)=ᶠ[𝓝 (0:ℂ)] id :=
    eventually_nhds_iff.mpr ⟨ball 0 1,
      fun z hz => hg.surjOn.rightInvOn_invFunOn hz,isOpen_ball,hzero⟩
  exact hc.deriv.symm.trans (by rw [heq.deriv_eq,deriv_id])

def inverseDiscChart (U : ℕ→Set ℂ) (f : ℕ→ℂ→ℂ) (n : ℕ) : ℂ→ℂ :=
  f 0 ∘ inverseChart (U n) (f n)

theorem inverseDiscChart_pointed (hU : ∀ n, IsOpen (U n))
    (hsub : ∀ n, U n⊆U 0) (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0)
    (n : ℕ) : IsPointedDiscInjectionOn (inverseDiscChart U f n) (ball 0 1) 0 := by
  have hm := inverseChart_mapsTo (hf n)
  have hm0 : MapsTo (inverseChart (U n) (f n)) (ball 0 1) (U 0) :=
    fun _ hz => hsub n (hm hz)
  refine ⟨(hf 0).differentiableOn.comp (inverseChart_differentiableOn (hU n) (hf n))
      hm0, (hf 0).mapsTo.comp hm0,?_,?_⟩
  · intro a ha b hb heq
    have hab := (hf 0).injOn (hsub n (hm ha)) (hsub n (hm hb)) heq
    have hra := (hf n).surjOn.rightInvOn_invFunOn ha
    have hrb := (hf n).surjOn.rightInvOn_invFunOn hb
    exact hra.symm.trans ((congrArg (f n) hab).trans hrb)
  · change f 0 (inverseChart (U n) (f n) 0)=0
    rw [inverseChart_zero (hf n),(hf 0).map_base]

theorem inverseDiscChart_deriv_mul (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0) (n : ℕ) :
    deriv (inverseDiscChart U f n) 0 * deriv (f n) z0=deriv (f 0) z0 := by
  have hzero : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hi := (inverseChart_differentiableOn (hU n) (hf n) 0 hzero).differentiableAt
    (isOpen_ball.mem_nhds hzero)
  have h0 := ((hf 0).differentiableOn z0 (hf 0).base_mem).differentiableAt
    ((hU 0).mem_nhds (hf 0).base_mem)
  have ho : HasDerivAt (f 0) (deriv (f 0) z0) (inverseChart (U n) (f n) 0) := by
    simpa only [inverseChart_zero (hf n)] using! h0.hasDerivAt
  have hc := (ho.comp 0 hi.hasDerivAt).deriv
  change deriv (f 0 ∘ inverseChart (U n) (f n)) 0 * deriv (f n) z0=_
  rw [hc]
  calc
    (deriv (f 0) z0 * deriv (inverseChart (U n) (f n)) 0) * deriv (f n) z0
        =deriv (f 0) z0 * (deriv (f n) z0 * deriv (inverseChart (U n) (f n)) 0) := by ring
    _=deriv (f 0) z0 := by rw [inverseChart_deriv_mul (hU n) (hf n),mul_one]

theorem inverseDiscChart_deriv_lower (hU : ∀ n, IsOpen (U n))
    (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0)
    {r : ℝ} (hr : 0<r) (hball : ∀ n, closedBall z0 r⊆U n) (n : ℕ) :
    r*‖deriv (f 0) z0‖≤‖deriv (inverseDiscChart U f n) 0‖ := by
  have hb : ‖deriv (f n) z0‖≤1/r :=
    TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le (hf n).differentiableOn hr
      (hball n) (fun w hw => (hf n).isPointedDiscInjectionOn.norm_le_one (hball n hw))
  have heq := congrArg norm (inverseDiscChart_deriv_mul hU hf n)
  rw [norm_mul] at heq
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg (deriv (inverseDiscChart U f n) 0))
  rw [heq] at hm
  have hh : ‖deriv (f 0) z0‖≤‖deriv (inverseDiscChart U f n) 0‖/r := by
    simpa only [one_div,div_eq_mul_inv,one_mul] using! hm
  simpa only [mul_comm] using! (le_div_iff₀ hr).mp hh

#print axioms inverseChart_mapsTo
#print axioms inverseChart_differentiableOn
#print axioms inverseChart_zero
#print axioms inverseChart_deriv_mul
#print axioms inverseDiscChart_pointed
#print axioms inverseDiscChart_deriv_mul
#print axioms inverseDiscChart_deriv_lower

end Cantor.InverseSpectral.Comb
