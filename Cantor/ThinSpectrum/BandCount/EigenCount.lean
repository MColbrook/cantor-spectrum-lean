module

public import Cantor.ThinSpectrum.BandCount.Frequency
public import Cantor.Operators.CompactWindow
public import Mathlib.Data.Set.Card

/-! # Counting actual spectral values in a bounded window

Compact resolvent supplies genuine domain eigenvectors. Distinct real
eigenvalues give orthogonal nonzero vectors in the genuine bounded-energy
spectral range. Its proved Fourier dimension bound counts the values.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_eq_zero_of_distinct_eigenvalues (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (x y : A.domain) {c d : ℝ} (hc : A x=(c:ℂ) • (x:H)) (hd : A y=(d:ℂ) • (y:H))
    (hcd : c≠d) : ⟪(x:H),(y:H)⟫_ℂ=0 := by
  have h := hA.isFormalAdjoint x y
  rw [hc,hd,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have hz : ((c:ℂ)-(d:ℂ))*⟪(x:H),(y:H)⟫_ℂ=0 := by linear_combination h
  have hne : (c:ℂ)-(d:ℂ)≠0 := sub_ne_zero.mpr (fun heq => hcd (Complex.ofReal_injective heq))
  exact (mul_eq_zero.mp hz).resolve_left hne

theorem realSpectrum_window_ncard_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (R : ℝ)
    [FiniteDimensional ℂ (window A hA R).range] :
    (A.realSpectrum ∩ Icc (-R) R).ncard ≤ Module.finrank ℂ (window A hA R).range := by
  classical
  let S := A.realSpectrum ∩ Icc (-R) R
  have hfinite' : S.Finite := by
    simpa only [S,inter_comm] using finite_realSpectrum_Icc_of_hasCompactResolvent A hcompact (-R) R
  letI : Fintype S := hfinite'.fintype
  have hex : ∀ e : S, ∃ x : A.domain, (x:H)≠0 ∧ A x=(e.val:ℂ) • (x:H) := by
    intro e
    exact (mem_spectrum_iff_eigenvector_of_hasCompactResolvent A hcompact (e.val:ℂ)).mp
      (LinearPMap.mem_realSpectrum_iff.mp e.property.1)
  choose x hx0 hxe using hex
  have hxrange (e : S) : (x e:H)∈(window A hA R).range := by
    have he : ‖(e.val:ℂ)‖ ≤ R := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_le.mpr e.property.2
    have hproj := LinearPMap.spectralPVM_proj_apply_of_apply_eq_smul hA
      (B := {s : ℝ | ‖(s:ℂ)‖ ≤ R})
      (measurableSet_le Complex.measurable_ofReal.norm measurable_const) (x e) (hxe e)
    have hmem : e.val∈{s : ℝ | ‖(s:ℂ)‖ ≤ R} := he
    have hind : {s : ℝ | ‖(s:ℂ)‖ ≤ R}.indicator (1 : ℝ → ℂ) e.val=1 :=
      Set.indicator_of_mem hmem (1 : ℝ → ℂ)
    rw [hind,one_smul] at hproj
    have hfixed : window A hA R (x e:H)=(x e:H) := by
      exact hproj
    exact ⟨(x e:H),hfixed⟩
  let v : S → (window A hA R).range := fun e => ⟨(x e:H),hxrange e⟩
  have hli : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro e he
      exact hx0 e (congrArg Subtype.val he)
    · intro e f hef
      change ⟪(x e:H),(x f:H)⟫_ℂ=0
      exact inner_eq_zero_of_distinct_eigenvalues A hA (x e) (x f) (hxe e) (hxe f)
        (fun h => hef (Subtype.ext h))
  simpa only [Set.fintypeCard_eq_ncard] using hli.fintype_card_le_finrank

theorem periodicSpectrum_ncard_bound (T : ℝ) [Fact (0 < T)]
    (V : C(AddCircle T, ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ((periodicSchrodinger T V).realSpectrum ∩ Icc (-R) R).ncard ≤
      2*cutoffIndex T (R+‖V‖)+1 := by
  let N := cutoffIndex T (R+‖V‖)
  have hT : 0 < T := Fact.out
  have hgap := cutoffIndex_gap hT (add_nonneg hR (norm_nonneg V))
  have hfreq := fun (n : ℤ) hn => frequency_inside_cutoff T hT N (n := n) hn
  haveI : FiniteDimensional ℂ
      (window (periodicSchrodinger T V) (periodicSchrodinger_isSelfAdjoint V) R).range := by
    change FiniteDimensional ℂ (periodicWindow V R).range
    exact periodicWindow_finiteDimensional V hR N hgap hfreq
  exact (realSpectrum_window_ncard_le (periodicSchrodinger T V)
    (periodicSchrodinger_isSelfAdjoint V) (periodicSchrodinger_hasCompactResolvent V) R).trans
      (periodicWindow_finrank_le V hR N hgap hfreq)

#print axioms inner_eq_zero_of_distinct_eigenvalues
#print axioms realSpectrum_window_ncard_le
#print axioms periodicSpectrum_ncard_bound

end Cantor.ThinSpectrum.BandCount
