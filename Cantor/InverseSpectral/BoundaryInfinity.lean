/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors; generalized by Codex (AI).
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.Complex.UpperLogContinuity
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Boundary limits inherit an actual whole-half-plane limit at infinity

Generalization of the pinned TauCeti SC infinity boundary-limit argument
(`SchwarzChristoffel/Infinity/Basic.lean`, revision
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0). The whole-half-plane and
finite boundary limits are actual input conclusions of earlier proofs.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Bornology Complex Filter Metric Set TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_boundaryValue_atInfinity {F : ℂ→ℂ} {v : ℂ}
    (hF : Tendsto F (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 v))
    {l : Filter ℝ} {L : ℝ→ℂ} (hl : Tendsto (fun x : ℝ=>|x|) l atTop)
    (hL : ∀ᶠx : ℝ in l,Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (L x))) :
    Tendsto L l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hmem : F⁻¹' closedBall v (epsilon/2)∈cobounded ℂ⊓𝓟 upperHalfPlaneSet :=
    hF (Metric.closedBall_mem_nhds _ (by positivity))
  obtain ⟨t1,ht1,t2,ht2,heq⟩ := Filter.mem_inf_iff.mp hmem
  obtain ⟨R,_,hRt1⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp ht1
  have hkey : ∀z : ℂ,R≤‖z‖ → z∈upperHalfPlaneSet → dist (F z) v≤epsilon/2 := by
    intro z hzR hzH
    have h : z∈t1∩t2 := ⟨hRt1 hzR,ht2 hzH⟩
    rw [←heq] at h
    exact h
  filter_upwards [hL,hl.eventually_ge_atTop (R+1)] with x hx hxbig
  have hnorm : ∀ᶠz in 𝓝[upperHalfPlaneSet] (x:ℂ),R≤‖z‖ := by
    have hopen : {z : ℂ|R<‖z‖}∈𝓝 (x:ℂ) := by
      apply (isOpen_lt continuous_const continuous_norm).mem_nhds
      have hnx : ‖(x:ℂ)‖=|x| := by simp
      simp only [Set.mem_ofPred_eq,hnx]
      linarith
    filter_upwards [nhdsWithin_le_nhds hopen] with z hz using hz.le
  have hle : dist (L x) v≤epsilon/2 := by
    apply le_of_tendsto (hx.dist tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin,hnorm] with z hzH hzR
    exact hkey z hzR hzH
  linarith

#print axioms tendsto_boundaryValue_atInfinity

end Cantor.InverseSpectral
