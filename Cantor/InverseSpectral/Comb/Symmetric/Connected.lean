module

public import Cantor.InverseSpectral.Comb.Symmetric.Domain
public import Mathlib.Analysis.Complex.Convex

/-! # Actual reflection symmetry and connectivity of the full slit domain -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Filter Metric
open scoped Topology BigOperators ComplexConjugate

variable {J : Type*} (D : Comb.Data J)

theorem signedPosition_flip (p : J × Bool) :
    D.signedPosition (p.1,!p.2) = -D.signedPosition p := by
  rcases p with ⟨j,b⟩
  cases b <;> simp [signedPosition]

theorem neg_conj_mem_symmetricDomain {z : ℂ} (hz : z ∈ D.symmetricDomain) :
    -conj z ∈ D.symmetricDomain := by
  refine ⟨by simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hz.1,fun p hp => ?_⟩
  have heq : z.re = D.signedPosition (p.1,!p.2) := by
    rw [D.signedPosition_flip]
    have h : -z.re = D.signedPosition p := by simpa only [Complex.neg_re,Complex.conj_re] using hp
    linarith
  simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using hz.2 (p.1,!p.2) heq

theorem neg_conj_mem_symmetricDomain_iff (z : ℂ) :
    -conj z ∈ D.symmetricDomain ↔ z ∈ D.symmetricDomain := by
  constructor
  · intro h
    simpa only [map_neg,starRingEnd_self_apply,neg_neg] using D.neg_conj_mem_symmetricDomain h
  · exact D.neg_conj_mem_symmetricDomain

theorem joinedIn_symmetric_vertical {z w : ℂ} (hz : z ∈ D.symmetricDomain)
    (hre : w.re = z.re) (him : z.im ≤ w.im) : JoinedIn D.symmetricDomain z w := by
  apply JoinedIn.of_segment_subset
  apply ((Comb.convex_vertical_up z).segment_subset
    (show z ∈ {v : ℂ | v.re=z.re ∧ z.im≤v.im} from ⟨rfl,le_rfl⟩)
    (show w ∈ {v : ℂ | v.re=z.re ∧ z.im≤v.im} from ⟨hre,him⟩)).trans
  intro v hv
  exact D.mem_symmetricDomain_of_re_eq_of_im_ge hz hv.1 hv.2

theorem joinedIn_symmetricDomain {z w : ℂ}
    (hz : z ∈ D.symmetricDomain) (hw : w ∈ D.symmetricDomain) :
    JoinedIn D.symmetricDomain z w := by
  let H : ℝ := ∑'j, D.height j
  let Y : ℝ := max z.im w.im+H+1
  let p : ℂ := (z.re:ℂ)+(Y:ℂ)*I
  let q : ℂ := (w.re:ℂ)+(Y:ℂ)*I
  have hH : 0 ≤ H := D.total_height_nonneg
  have hY : H < Y := by dsimp only [Y];linarith [le_max_left z.im w.im,hz.1]
  have hp : p ∈ {v : ℂ | H < v.im} := by
    change H < p.im
    simpa only [p,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hY
  have hq : q ∈ {v : ℂ | H < v.im} := by
    change H < q.im
    simpa only [q,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hY
  have hzP : JoinedIn D.symmetricDomain z p := by
    apply D.joinedIn_symmetric_vertical hz
    · simp [p]
    · have hzy : z.im ≤ Y := by dsimp only [Y];linarith [le_max_left z.im w.im]
      simpa only [p,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hzy
  have hwQ : JoinedIn D.symmetricDomain w q := by
    apply D.joinedIn_symmetric_vertical hw
    · simp [q]
    · have hwy : w.im ≤ Y := by dsimp only [Y];linarith [le_max_right z.im w.im]
      simpa only [q,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hwy
  have hc : Convex ℝ {v : ℂ | H < v.im} := by
    intro u hu v hv a b ha hb hab
    have h := (convex_Ioi H) hu hv ha hb hab
    change H < (a • u+b • v).im
    simpa only [Complex.add_im,Complex.smul_im,smul_eq_mul,mem_Ioi] using! h
  have hPQ : JoinedIn {v : ℂ | H < v.im} p q :=
    JoinedIn.of_segment_subset (hc.segment_subset hp hq)
  exact (hzP.trans (hPQ.mono D.symmetric_top_strip_subset)).trans hwQ.symm

theorem isConnected_symmetricDomain : IsConnected D.symmetricDomain := by
  have hi : I ∈ D.symmetricDomain := by simpa using D.imaginary_mem_symmetricDomain (t:=1) zero_lt_one
  have hp : IsPathConnected D.symmetricDomain := ⟨I,hi,fun w hw => D.joinedIn_symmetricDomain hi hw⟩
  exact hp.isConnected

#print axioms signedPosition_flip
#print axioms neg_conj_mem_symmetricDomain
#print axioms neg_conj_mem_symmetricDomain_iff
#print axioms joinedIn_symmetric_vertical
#print axioms joinedIn_symmetricDomain
#print axioms isConnected_symmetricDomain

end Cantor.InverseSpectral.Comb.Data
