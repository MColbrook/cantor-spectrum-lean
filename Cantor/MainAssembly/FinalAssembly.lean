module

public import Cantor.MainAssembly.GeometricAssembly
public import Cantor.MainAssembly.CoordinateAssembly

/-! # The complete main-theorem assembly, given a proof of Proposition 4.1

`InverseRealizationStatement` records the full outstanding inverse theorem.
It is a proposition definition, not an axiom or a supplied operator bundle.
The theorem here explicitly takes a proof of that proposition and assembles
the full actual conclusion. This is a supporting implication: it is not
claimed as an unconditional proof of either numbered paper result. The final
paper theorem must apply it to a kernel-checked inverse existence proof.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.Operators Cantor.EuclideanTensor
open scoped BoundedContinuousFunction Pointwise BigOperators

/-- Full inverse realization on the original class of homogeneous half-line
sets, with their actual countable complementary gaps and exact norm bound. -/
def InverseRealizationStatement : Prop :=
  ∀ E : Set ℝ, IsClosed E → IsLeast E 0 → ¬BddAbove E →
    (∃ kappa : ℝ, 0<kappa ∧ ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) →
    Summable (ComplementaryGap.width (E:=E)) →
    ∃ w : ℝ→ᵇℝ, Cantor.BohrAlmostPeriodic w ∧ SchrodingerPureAC w ∧
      schrodingerSpectrum w=E ∧ ‖w‖≤∑' g : ComplementaryGap E, g.width

/-- Every conclusion of Theorem 1.1 in dimension k+1, k≥1, follows from
a proof of the full inverse theorem. No weaker spectral object is used. -/
theorem main_construction_from_inverse_proof (hinverse : InverseRealizationStatement)
    {k : ℕ} (hk : 1≤k) {eta epsilon : ℝ} (heta : 0<eta)
    (hepsilon : 0<epsilon) (hepsilon1 : epsilon<1) :
    ∃ u w : ℝ→ᵇℝ, ∃ C : Set ℝ,
      Cantor.LimitPeriodic u ∧ Cantor.BohrAlmostPeriodic w ∧
      Cantor.BohrAlmostPeriodic (Cantor.repeatedSeparatedPotential u w k) ∧
      ‖Cantor.repeatedSeparatedPotential u w k‖<eta ∧
      schrodingerSpectrum (Cantor.repeatedSeparatedPotential u w k)=C∪Ici 1 ∧
      SchrodingerPureAC (Cantor.repeatedSeparatedPotential u w k) ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
      C⊆Icc 0 1 ∧ 0∈C ∧ 1∈C ∧ ENNReal.ofReal (1-epsilon)<volume C ∧
      (∀ x∈C, ∀ r : ℝ, 0<r → r≤1 →
        ENNReal.ofReal ((7/32:ℝ)*r)≤volume (C∩Ioo (x-r) (x+r))) := by
  have hkpos : 0<k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hkr : (0:ℝ)<k := by exact_mod_cast hkpos
  let gamma : ℝ := min epsilon (eta/2)/2
  have hminpos : 0<min epsilon (eta/2) := lt_min hepsilon (by linarith)
  have hgamma : 0<gamma := half_pos hminpos
  have hgammaE : gamma<epsilon := by
    have h := min_le_left epsilon (eta/2)
    dsimp [gamma]
    linarith
  have hgammaEta : gamma<eta/2 := by
    have h := min_le_right epsilon (eta/2)
    dsimp [gamma]
    linarith
  have hgamma1 : gamma<1 := hgammaE.trans hepsilon1
  have halpha : 0<eta/(2*(k:ℝ)) := div_pos heta (mul_pos (by norm_num) hkr)
  obtain ⟨u,hLP,hunorm,humin,B,C,hBcompact,hBsub,hB0,hB1,hEclosed,hEmin,hEunbounded,
      hEden,hgapSum,hgapBound,hCnonempty,hCcompact,hCperfect,hCND,hCsub,hC0,hC1,
      hCm,hCden,hsum⟩ := exists_actual_geometric_assembly halpha hgamma hgamma1 hk
  obtain ⟨w,hwAP,hwAC,hwSpectrum,hwnorm⟩ := hinverse (halfLineSet B) hEclosed hEmin hEunbounded
    ⟨7/16,by norm_num,hEden⟩ hgapSum
  have hwnorm' : ‖w‖<eta/2 := hwnorm.trans_lt (hgapBound.trans hgammaEta)
  refine ⟨u,w,C,hLP,hwAP,Cantor.bohrAlmostPeriodic_repeatedSeparatedPotential hLP hwAP k,
    Cantor.norm_repeatedSeparatedPotential_lt hkpos hunorm hwnorm',?_,
    schrodingerPureAC_repeatedSeparatedPotential u w k hwAC,hCnonempty,hCcompact,hCperfect,
    hCND,hCsub,hC0,hC1,?_,hCden⟩
  · rw [schrodingerSpectrum_repeatedSeparatedPotential,hwSpectrum]
    exact hsum
  · exact (ENNReal.ofReal_le_ofReal (by linarith : 1-epsilon≤1-gamma)).trans_lt hCm

#print axioms main_construction_from_inverse_proof

end Cantor.MainAssembly
