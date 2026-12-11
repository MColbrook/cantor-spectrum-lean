module

public import Cantor.ThinSpectrum.MatrixGrowth
public import Mathlib.Tactic.FieldSimp

/-!
# Explicit positive-imaginary Floquet data for elliptic real matrices

A determinant-one real 2×2 matrix with absolute trace less than two has an
eigenvector (1,x+iy) with y>0 and an eigenvalue a+ib of modulus one. The proof
constructs x,y explicitly from the actual entries; it does not assume an
elliptic conjugacy or a Floquet-solution oracle.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

theorem elliptic_offDiagonal_ne_zero {A : Matrix2} (hdet : A.det=1)
    (htrace : |A 0 0+A 1 1| < 2) : A 0 1≠0 := by
  intro hb
  have hd : A 0 0*A 1 1=1 := by simpa [Matrix.det_fin_two,hb] using hdet
  have hs := sq_abs (A 0 0+A 1 1)
  nlinarith [sq_nonneg (A 0 0-A 1 1),abs_nonneg (A 0 0+A 1 1)]

theorem exists_elliptic_floquet_data {A : Matrix2} (hdet : A.det=1)
    (htrace : |A 0 0+A 1 1| < 2) :
    ∃ x y a b : ℝ, 0 < y ∧ a^2+b^2=1 ∧
      A 0 0+A 0 1*x=a ∧ A 0 1*y=b ∧
      A 1 0+A 1 1*x=a*x-b*y ∧ A 1 1*y=b*x+a*y := by
  let aa := A 0 0
  let bb := A 0 1
  let cc := A 1 0
  let dd := A 1 1
  have hbb : bb≠0 := elliptic_offDiagonal_ne_zero hdet htrace
  have hd : aa*dd-bb*cc=1 := by simpa only [Matrix.det_fin_two] using hdet
  let delta := 4-(aa+dd)^2
  have hdelta : 0 < delta := by
    have hs := sq_abs (A 0 0+A 1 1)
    dsimp [delta,aa,dd]
    nlinarith [abs_nonneg (A 0 0+A 1 1)]
  let x := (dd-aa)/(2*bb)
  let y := Real.sqrt delta/(2*|bb|)
  have hy : 0 < y := div_pos (Real.sqrt_pos.mpr hdelta)
    (mul_pos (by norm_num) (abs_pos.mpr hbb))
  have hx : bb*x=(dd-aa)/2 := by dsimp [x]; field_simp
  have hy2 : (bb*y)^2=delta/4 := by
    dsimp [y]
    simp only [mul_pow,div_pow,Real.sq_sqrt hdelta.le,sq_abs]
    field_simp
    ring
  let a := aa+bb*x
  let b := bb*y
  have ha : a=(aa+dd)/2 := by dsimp [a]; rw [hx]; ring
  have hab : a^2+b^2=1 := by rw [ha,show b^2=delta/4 by exact hy2]; dsimp [delta]; ring
  have hsecond : cc+dd*x=a*x-b*y := by
    apply mul_left_cancel₀ hbb
    calc
      bb*(cc+dd*x)=bb*cc+dd*(bb*x) := by ring
      _ = bb*cc+dd*((dd-aa)/2) := by rw [hx]
      _ = aa*((dd-aa)/2)+((dd-aa)/2)^2-delta/4 := by dsimp [delta]; nlinarith [hd]
      _ = aa*(bb*x)+(bb*x)^2-(bb*y)^2 := by rw [hx,hy2]
      _ = bb*(a*x-b*y) := by dsimp [a,b]; ring
  have himag : dd*y=b*x+a*y := by
    dsimp [a,b]
    calc
      dd*y=(aa+2*(bb*x))*y := by rw [hx]; ring
      _ = _ := by ring
  exact ⟨x,y,a,b,hy,hab,rfl,rfl,hsecond,himag⟩

#print axioms elliptic_offDiagonal_ne_zero
#print axioms exists_elliptic_floquet_data

end Cantor.ThinSpectrum
