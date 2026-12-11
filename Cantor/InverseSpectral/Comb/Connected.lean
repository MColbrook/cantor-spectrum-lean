module

public import Cantor.InverseSpectral.Comb.Domain
public import Mathlib.Analysis.Convex.PathConnected

/-! # Path connectivity of the actual quadrant comb

Raise each point vertically above all slit heights, join horizontally in
the top strip, and return vertically. This constructs genuine paths in the
domain even when the slit positions have arbitrary accumulation.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Complex Set
open scoped BigOperators

theorem convex_vertical_up (z : ℂ) :
    Convex ℝ {w : ℂ | w.re=z.re ∧ z.im≤w.im} := by
  intro u hu v hv a b ha hb hab
  constructor
  · simp only [Complex.add_re,Complex.smul_re,hu.1,hv.1,smul_eq_mul]
    rw [←add_mul,hab,one_mul]
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    calc
      z.im = a*z.im+b*z.im := by rw [←add_mul,hab,one_mul]
      _ ≤ a*u.im+b*v.im := add_le_add
        (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)

theorem convex_top_strip (H : ℝ) :
    Convex ℝ {w : ℂ | 0<w.re ∧ H<w.im} := by
  intro u hu v hv a b ha hb hab
  constructor
  · have h := (convex_Ioi (0:ℝ)) hu.1 hv.1 ha hb hab
    simpa only [Complex.add_re,Complex.smul_re,smul_eq_mul,mem_Ioi] using! h
  · have h := (convex_Ioi H) hu.2 hv.2 ha hb hab
    simpa only [Complex.add_im,Complex.smul_im,smul_eq_mul,mem_Ioi] using! h

namespace Data

variable {J : Type*} (D : Data J)

theorem joinedIn_of_re_eq_of_im_ge {z w : ℂ} (hz : z∈D.domain)
    (hre : w.re=z.re) (him : z.im≤w.im) : JoinedIn D.domain z w := by
  apply JoinedIn.of_segment_subset
  apply ((convex_vertical_up z).segment_subset (show z∈{w : ℂ | w.re=z.re ∧ z.im≤w.im}
    from ⟨rfl,le_rfl⟩) (show w∈{w : ℂ | w.re=z.re ∧ z.im≤w.im} from ⟨hre,him⟩)).trans
  intro p hp
  exact D.mem_of_re_eq_of_im_ge hz hp.1 hp.2

theorem joinedIn_domain {z w : ℂ} (hz : z∈D.domain) (hw : w∈D.domain) :
    JoinedIn D.domain z w := by
  let H : ℝ := ∑' j, D.height j
  let Y : ℝ := max z.im w.im+H+1
  let p : ℂ := (z.re:ℂ)+(Y:ℂ)*I
  let q : ℂ := (w.re:ℂ)+(Y:ℂ)*I
  have hH : 0≤H := D.total_height_nonneg
  have hY : H<Y := by dsimp [Y]; have := le_max_left z.im w.im; linarith [hz.2.1]
  have hp : p∈{v : ℂ | 0<v.re ∧ H<v.im} := by
    change 0<p.re ∧ H<p.im
    simpa only [p,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,
      Complex.mul_im,mul_one,zero_mul,zero_add] using (show 0<z.re ∧ H<Y from ⟨hz.1,hY⟩)
  have hq : q∈{v : ℂ | 0<v.re ∧ H<v.im} := by
    change 0<q.re ∧ H<q.im
    simpa only [q,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,
      Complex.mul_im,mul_one,zero_mul,zero_add] using (show 0<w.re ∧ H<Y from ⟨hw.1,hY⟩)
  have hzP : JoinedIn D.domain z p := by
    apply D.joinedIn_of_re_eq_of_im_ge hz
    · simp [p]
    · have hzy : z.im≤Y := by dsimp [Y]; have := le_max_left z.im w.im; linarith
      simpa [p] using hzy
  have hwQ : JoinedIn D.domain w q := by
    apply D.joinedIn_of_re_eq_of_im_ge hw
    · simp [q]
    · have hwy : w.im≤Y := by dsimp [Y]; have := le_max_right z.im w.im; linarith
      simpa [q] using hwy
  have hPQ : JoinedIn {v : ℂ | 0<v.re ∧ H<v.im} p q :=
    JoinedIn.of_segment_subset ((convex_top_strip H).segment_subset hp hq)
  exact (hzP.trans (hPQ.mono D.top_strip_subset)).trans hwQ.symm

theorem isPathConnected_domain : IsPathConnected D.domain := by
  obtain ⟨z,hz⟩ := D.nonempty_domain
  exact ⟨z,hz,fun w hw => D.joinedIn_domain hz hw⟩

theorem isConnected_domain : IsConnected D.domain := D.isPathConnected_domain.isConnected

#print axioms joinedIn_of_re_eq_of_im_ge
#print axioms joinedIn_domain
#print axioms isPathConnected_domain
#print axioms isConnected_domain

end Data

#print axioms convex_vertical_up
#print axioms convex_top_strip

end Cantor.InverseSpectral.Comb
