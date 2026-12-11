module

public import Cantor.ThinSpectrum.ThinLimit
public import Cantor.CoverAsymptotics.FiniteSumCovers
public import Cantor.CantorConstruction

/-! # Constructing the actual geometric data from the actual thin spectrum

The full thin-spectrum proposition supplies the actual compact spectral
slice. Exact finite interval covers and their k-fold sums satisfy the
geometric theorem's rate after discarding finitely many indices. Applying
the proved construction gives B with every original constant retained.
-/

@[expose] public section

noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Filter Cantor.Operators Cantor.ThinSpectrum
open scoped BoundedContinuousFunction Pointwise Topology

theorem intervalCovers_of_thin_starts {K : Set ℝ} {c : ℝ} {T : ℕ → ℝ}
    (hcover : ∀ n : ℕ, ∃ S : Finset ℝ, (S.card:ℝ) ≤ c*T n ∧
      ∀ E∈K, ∃ a∈S, E∈Icc a (a+2*Real.exp (-Real.sqrt (T n)))) :
    Cantor.IntervalCovers K (fun n => ⌈c*T n⌉₊)
      (fun n => 2*Real.exp (-Real.sqrt (T n))) := by
  classical
  intro n
  obtain ⟨S,hS,hcovers⟩ := hcover n
  let rho := 2*Real.exp (-Real.sqrt (T n))
  let P := S.image (fun a => (a,a+rho))
  have hcard : S.card ≤ ⌈c*T n⌉₊ := by
    have hreal := hS.trans (Nat.le_ceil (c*T n))
    exact_mod_cast hreal
  refine ⟨P,(Finset.card_image_le).trans hcard,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hrho : 0 < rho := by dsimp only [rho]; positivity
    exact ⟨by dsimp only; linarith,by dsimp only; linarith⟩
  · intro E hE
    obtain ⟨a,ha,hinterval⟩ := hcovers E hE
    exact mem_iUnion.mpr ⟨(a,a+rho),mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,hinterval⟩⟩

theorem exists_thin_and_homogeneous_cantor {alpha gamma : ℝ} (halpha : 0 < alpha)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : ℝ →ᵇ ℝ, Cantor.LimitPeriodic u ∧ ‖u‖ < alpha ∧
      IsLeast (schrodingerSpectrum u) 0 ∧ ∃ B : Set ℝ,
        IsCompact B ∧ B⊆Icc 0 1 ∧ 0∈B ∧ 1∈B ∧
        ENNReal.ofReal (1-gamma) < volume B ∧
        IsNowhereDense (Cantor.minkowskiCopies k (schrodingerSpectrum u ∩ Icc 0 1)+B) ∧
        (∀ x∈B, ∀ r : ℝ, 0<r → r≤1 →
          ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r))) ∧
        B.Nonempty ∧ Perfect B ∧ IsNowhereDense B := by
  obtain ⟨u,hLP,hnorm,hmin,c,hc,T,hTlim,hcovers⟩ := exists_thin_limit_periodic_spectrum halpha
  let K := schrodingerSpectrum u ∩ Icc (0:ℝ) 1
  have hK0 : 0∈K := ⟨hmin.1,by norm_num⟩
  have hKcompact : IsCompact K := isCompact_Icc.inter_left (isClosed_schrodingerSpectrum u)
  have hKcovers := intervalCovers_of_thin_starts (fun n => (hcovers n).2)
  obtain ⟨N,hDcovers,hM,hrho,hratio⟩ :=
    Cantor.exists_admissible_thin_copies_covers hc hTlim hKcovers hk
  have hDcompact := Cantor.isCompact_minkowskiCopies hKcompact k
  have hD0 := Cantor.zero_mem_minkowskiCopies hK0 k
  obtain ⟨B,hB⟩ := Cantor.homogeneous_cantor_nowhere_dense_sum hDcompact ⟨0,hD0⟩
    hDcovers hM hrho hratio hgamma hgamma1
  exact ⟨u,hLP,hnorm,hmin,B,hB⟩

#print axioms intervalCovers_of_thin_starts
#print axioms exists_thin_and_homogeneous_cantor

end Cantor.MainAssembly
