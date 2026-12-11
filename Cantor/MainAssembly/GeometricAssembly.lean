module

public import Cantor.MainAssembly.GeometricInputs
public import Cantor.MainAssembly.HalfLineData
public import Cantor.MainAssembly.SpectralSets

/-! # Unconditional actual geometric and spectral-set data for Theorem 1.1

Only the paper's positive parameters and positive repeated-sum dimension are
inputs. The actual thin potential, actual Cantor sets, prescribed homogeneous
half-line set and its strict summable gap budget are all constructed.
The realization of that last set as an operator spectrum is a separate input
to the final main theorem, not asserted by this geometric construction.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.ThinSpectrum
open scoped BoundedContinuousFunction Pointwise BigOperators

theorem exists_actual_geometric_assembly {alpha gamma : ℝ} (halpha : 0<alpha)
    (hgamma : 0<gamma) (hgamma1 : gamma<1) {k : ℕ} (hk : 1≤k) :
    ∃ u : ℝ→ᵇℝ, Cantor.LimitPeriodic u ∧ ‖u‖<alpha ∧
      IsLeast (schrodingerSpectrum u) 0 ∧ ∃ B C : Set ℝ,
        IsCompact B ∧ B⊆Icc 0 1 ∧ 0∈B ∧ 1∈B ∧
        IsClosed (halfLineSet B) ∧ IsLeast (halfLineSet B) 0 ∧
        ¬BddAbove (halfLineSet B) ∧
        (∀ x∈halfLineSet B, ∀ r : ℝ, 0<r →
          ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (halfLineSet B∩Ioo (x-r) (x+r))) ∧
        Summable (ComplementaryGap.width (E:=halfLineSet B)) ∧
        (∑' g : ComplementaryGap (halfLineSet B),g.width)<gamma ∧
        C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
        C⊆Icc 0 1 ∧ 0∈C ∧ 1∈C ∧ ENNReal.ofReal (1-gamma)<volume C ∧
        (∀ x∈C, ∀ r : ℝ, 0<r → r≤1 →
          ENNReal.ofReal ((7/32:ℝ)*r) ≤ volume (C∩Ioo (x-r) (x+r))) ∧
        Cantor.minkowskiCopies k (schrodingerSpectrum u)+halfLineSet B=C∪Ici 1 := by
  obtain ⟨u,hLP,hnorm,hmin,B,hBcompact,hBsub,hB0,hB1,hBm,hND,hBden,_⟩ :=
    exists_thin_and_homogeneous_cantor halpha hgamma hgamma1 hk
  let K := schrodingerSpectrum u ∩ Icc (0:ℝ) 1
  let D := Cantor.minkowskiCopies k K
  have hK0 : (0:ℝ)∈K := ⟨hmin.1,by norm_num⟩
  have hDcompact : IsCompact D := Cantor.isCompact_minkowskiCopies
    (isCompact_Icc.inter_left (isClosed_schrodingerSpectrum u)) k
  have hD0 : (0:ℝ)∈D := Cantor.zero_mem_minkowskiCopies hK0 k
  have hDnonneg : D⊆Ici 0 := Cantor.nonnegative_minkowskiCopies
    (fun x (hx : x∈K) => hmin.2 hx.1) k
  obtain ⟨C,hCeq,hCnonempty,hCcompact,hCperfect,hCND,hCsub,hC0,hC1,hCm,hCden⟩ :=
    Cantor.geometric_assembly hDcompact hDnonneg hD0 hBcompact hBsub hB0 hB1 hND hBm hBden
  obtain ⟨hgapSum,hgapBound⟩ := halfLineSet_gap_sum hBcompact hBsub hB0 hB1 hgamma1 hBm
  refine ⟨u,hLP,hnorm,hmin,B,C,hBcompact,hBsub,hB0,hB1,
    halfLineSet_isClosed hBcompact,halfLineSet_isLeast hBsub hB0,
    halfLineSet_unbounded B,halfLineSet_density hBsub hB0 hBden,hgapSum,hgapBound,
    hCnonempty,hCcompact,hCperfect,hCND,hCsub,hC0,hC1,hCm,hCden,?_⟩
  rw [repeated_spectrum_halfLine_identity (fun _ hx => hmin.2 hx) hmin.1 hBsub k]
  rw [hCeq]

#print axioms exists_actual_geometric_assembly

end Cantor.MainAssembly
