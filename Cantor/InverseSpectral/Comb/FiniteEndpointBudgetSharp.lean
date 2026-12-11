module

public import Cantor.InverseSpectral.Comb.FiniteEndpointBudget

/-! # Genus-independent physical endpoint localization

Packing ordered disjoint physical gaps to the origin increases their
square-root lengths. Their total square-root length is therefore at
most the square root of their total physical length. Actual band
expansion then gives endpoint bounds independent of the finite genus.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set
open scoped BigOperators

theorem sqrt_increment_le_of_left_le {s a w : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) (hw : 0 < w) :
    Real.sqrt (a+w)-Real.sqrt a ≤ Real.sqrt (s+w)-Real.sqrt s := by
  have ha : 0 ≤ a := hs.trans hsa
  have hsp : 0 < s+w := by linarith
  have hap : 0 < a+w := by linarith
  have hdenS : 0 < Real.sqrt (s+w)+Real.sqrt s :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hsp) (Real.sqrt_nonneg s)
  have hdenA : 0 < Real.sqrt (a+w)+Real.sqrt a :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hap) (Real.sqrt_nonneg a)
  have hden : Real.sqrt (s+w)+Real.sqrt s ≤ Real.sqrt (a+w)+Real.sqrt a :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hsa)
  have hfirst : Real.sqrt (a+w)-Real.sqrt a = w/(Real.sqrt (a+w)+Real.sqrt a) := by
    apply (eq_div_iff hdenA.ne').mpr
    nlinarith [Real.sq_sqrt hap.le,Real.sq_sqrt ha]
  have hsecond : Real.sqrt (s+w)-Real.sqrt s = w/(Real.sqrt (s+w)+Real.sqrt s) := by
    apply (eq_div_iff hdenS.ne').mpr
    nlinarith [Real.sq_sqrt hsp.le,Real.sq_sqrt hs]
  rw [hfirst,hsecond]
  exact div_le_div_of_nonneg_left hw.le hdenS hden

end Cantor.InverseSpectral.Comb

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set
open Cantor.InverseSpectral.Comb
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def prefixPhysicalWidth (n : ℕ) (hn : n ≤ N) : ℝ :=
  ∑ i : Fin n, (D.right (Fin.castLE hn i)-D.left (Fin.castLE hn i))

def prefixRootWidth (n : ℕ) (hn : n ≤ N) : ℝ :=
  ∑ i : Fin n, (Real.sqrt (D.right (Fin.castLE hn i))-Real.sqrt (D.left (Fin.castLE hn i)))

theorem prefixPhysicalWidth_succ {n : ℕ} (hn : n+1 ≤ N) :
    D.prefixPhysicalWidth (n+1) hn = D.prefixPhysicalWidth n (by omega)+
      (D.right ⟨n,by omega⟩-D.left ⟨n,by omega⟩) := by
  unfold prefixPhysicalWidth
  rw [Fin.sum_univ_castSucc]
  rfl

theorem prefixRootWidth_succ {n : ℕ} (hn : n+1 ≤ N) :
    D.prefixRootWidth (n+1) hn = D.prefixRootWidth n (by omega)+
      (Real.sqrt (D.right ⟨n,by omega⟩)-Real.sqrt (D.left ⟨n,by omega⟩)) := by
  unfold prefixRootWidth
  rw [Fin.sum_univ_castSucc]
  rfl

theorem prefix_root_packing_bound (n : ℕ) (hn : n ≤ N) :
    0 ≤ D.prefixPhysicalWidth n hn ∧
      D.prefixRootWidth n hn ≤ Real.sqrt (D.prefixPhysicalWidth n hn) ∧
      ∀ j : Fin N, n ≤ j.val → D.prefixPhysicalWidth n hn ≤ D.left j := by
  induction n with
  | zero =>
    simp only [prefixPhysicalWidth,prefixRootWidth,Fin.sum_univ_zero,Real.sqrt_zero,le_refl,true_and]
    exact fun j hj => (D.left_pos j).le
  | succ n ih =>
    obtain ⟨hP,hroot,hbefore⟩ := ih (by omega)
    let j : Fin N := ⟨n,by omega⟩
    have hbound : D.prefixPhysicalWidth n (by omega) ≤ D.left j := hbefore j le_rfl
    have hw : 0 < D.right j-D.left j := sub_pos.mpr (D.width_pos j)
    have hstep := sqrt_increment_le_of_left_le hP hbound hw
    have harg : D.left j+(D.right j-D.left j) = D.right j := by ring
    rw [harg] at hstep
    rw [D.prefixPhysicalWidth_succ hn,D.prefixRootWidth_succ hn]
    refine ⟨by linarith,?_,?_⟩
    · change D.prefixRootWidth n _+(Real.sqrt (D.right j)-Real.sqrt (D.left j)) ≤
        Real.sqrt (D.prefixPhysicalWidth n _+(D.right j-D.left j))
      linarith
    · intro k hk
      have hjk : j < k := by change n < k.val;omega
      have hsep := D.separated j k hjk
      change D.prefixPhysicalWidth n _+(D.right j-D.left j) ≤ D.left k
      linarith

theorem prefixPhysicalWidth_le_total (n : ℕ) (hn : n ≤ N) :
    D.prefixPhysicalWidth n hn ≤ ∑ j : Fin N, (D.right j-D.left j) := by
  let e : Fin n → Fin N := Fin.castLE hn
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    have hv : (e i).val = (e j).val := congrArg (fun k : Fin N => k.val) hij
    exact hv
  calc
    _ = ∑ j ∈ Finset.univ.image e, (D.right j-D.left j) :=
      (Finset.sum_image (fun i hi j hj hij => he hij)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => (sub_pos.mpr (D.width_pos j)).le)

theorem sqrt_left_le_base_add_prefixRootWidth (j : Fin N) :
    Real.sqrt (D.left j) ≤ D.finiteSlitBase j+D.prefixRootWidth j.val j.isLt.le := by
  have aux : ∀ n : ℕ, ∀ (j : Fin N) (hj : j.val = n),
      Real.sqrt (D.left j) ≤ D.finiteSlitBase j+D.prefixRootWidth n (by omega) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      simpa only [prefixRootWidth,Fin.sum_univ_zero,add_zero] using D.sqrt_initial_band_bound j hj
    | succ n ih =>
      intro j hj
      let i : Fin N := ⟨n,by omega⟩
      have hij : i.val+1 = j.val := by dsimp only [i];omega
      have hp := ih i rfl
      have hb := D.sqrt_consecutive_band_bound hij
      rw [D.prefixRootWidth_succ (by omega)]
      change Real.sqrt (D.left j) ≤ D.finiteSlitBase j+
        (D.prefixRootWidth n _+(Real.sqrt (D.right i)-Real.sqrt (D.left i)))
      linarith
  exact aux j.val j rfl

theorem sqrt_left_le_base_add_sqrt_budget {G : ℝ}
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G) (j : Fin N) :
    Real.sqrt (D.left j) ≤ D.finiteSlitBase j+Real.sqrt G := by
  have hpack := (D.prefix_root_packing_bound j.val j.isLt.le).2.1
  have htotal := (D.prefixPhysicalWidth_le_total j.val j.isLt.le).trans hG
  exact (D.sqrt_left_le_base_add_prefixRootWidth j).trans
    (add_le_add le_rfl (hpack.trans (Real.sqrt_le_sqrt htotal)))

theorem right_le_base_sqrt_budget {G : ℝ}
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G) (j : Fin N) :
    D.right j ≤ (D.finiteSlitBase j+Real.sqrt G)^2+G := by
  have hroot := D.sqrt_left_le_base_add_sqrt_budget hG j
  have hwidth := D.finite_gap_width_le_budget hG j
  have hup : 0 ≤ D.finiteSlitBase j+Real.sqrt G :=
    add_nonneg (D.finiteSlitBase_pos j).le (Real.sqrt_nonneg G)
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg (D.left j)) hroot 2
  rw [Real.sq_sqrt (D.left_pos j).le] at hsquare
  linarith

theorem right_le_uniform_base_sqrt_budget {G U : ℝ}
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G)
    (hbase : ∀ j : Fin N, D.finiteSlitBase j ≤ U) (j : Fin N) :
    D.right j ≤ (U+Real.sqrt G)^2+G := by
  have hroot := D.sqrt_left_le_base_add_sqrt_budget hG j
  have hroot' : Real.sqrt (D.left j) ≤ U+Real.sqrt G := by linarith [hbase j]
  have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg (D.left j)) hroot' 2
  rw [Real.sq_sqrt (D.left_pos j).le] at hsquare
  have hwidth := D.finite_gap_width_le_budget hG j
  linarith

#print axioms Cantor.InverseSpectral.Comb.sqrt_increment_le_of_left_le
#print axioms prefixPhysicalWidth_succ
#print axioms prefixRootWidth_succ
#print axioms prefix_root_packing_bound
#print axioms prefixPhysicalWidth_le_total
#print axioms sqrt_left_le_base_add_prefixRootWidth
#print axioms sqrt_left_le_base_add_sqrt_budget
#print axioms right_le_base_sqrt_budget
#print axioms right_le_uniform_base_sqrt_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
