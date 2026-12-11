module

public import Cantor.Merging

/-! # A definition-free statement of the full interval-merging lemma

The public statement uses only ordered endpoint pairs and actual open sets,
so it can be audited in a Challenge importing canonical Mathlib alone.
-/

public section

namespace Cantor

open Set
open scoped BigOperators

theorem interval_merging_pairs (S : Finset (ℝ×ℝ)) {M : ℕ} {delta tau : ℝ}
    (_hM : 1≤M) (hcard : S.card≤M) (hdelta : 0<delta) (htau : 1≤tau)
    (hproper : ∀ p∈S, p.1<p.2) (hlen : ∀ p∈S, p.2-p.1≤delta) :
    ∃ G : Finset (ℝ×ℝ), G.card≤M ∧ (∀ p∈G, p.1<p.2) ∧
      (∀ p∈S, ∃ q∈G, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ q∈G, ∃ p∈S, Ioo p.1 p.2 ⊆ Ioo q.1 q.2) ∧
      (∀ p∈G, ∀ q∈G, p≠q →
        tau*min (p.2-p.1) (q.2-q.1) ≤ max 0 (max (q.1-p.2) (p.1-q.2))) ∧
      (∀ p∈G, ∀ q∈G, p≠q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
      G.sum (fun p : ℝ×ℝ => p.2-p.1) ≤ delta*(M:ℝ)^(Real.log (tau+2)/Real.log 2) := by
  classical
  let lift : {p // p∈S} → Merging.Interval := fun p => ⟨p.1.1,p.1.2,hproper p.1 p.2⟩
  let T := S.attach.image lift
  have hTcard : T.card≤M := by
    calc
      T.card ≤ S.attach.card := Finset.card_image_le
      _ = S.card := Finset.card_attach
      _ ≤ M := hcard
  have hTlen : ∀ I∈T, I.length≤delta := by
    intro I hI
    obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hI
    exact hlen p.1 p.2
  obtain ⟨G,hGcard,hcover,hsupport,hsep,_hpoint,hdisj,hcost⟩ :=
    Merging.merging T hTcard hdelta htau hTlen
  let forget : Merging.Interval → ℝ×ℝ := fun I => (I.left,I.right)
  have hforget : Function.Injective forget := by
    intro I J h
    apply Merging.Interval.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  refine ⟨G.image forget,Finset.card_image_le.trans hGcard,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨I,_hI,rfl⟩ := Finset.mem_image.mp hp
    exact I.proper
  · intro p hp
    have hIp : lift ⟨p,hp⟩ ∈ T := Finset.mem_image_of_mem lift (Finset.mem_attach S ⟨p,hp⟩)
    obtain ⟨J,hJ,hIJ⟩ := hcover (lift ⟨p,hp⟩) hIp
    exact ⟨forget J,Finset.mem_image_of_mem forget hJ,hIJ⟩
  · intro q hq
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨I,hI,hIJ⟩ := hsupport J hJ
    obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hI
    exact ⟨p.1,p.2,hIJ⟩
  · intro p hp q hq hpq
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hq
    have hIJ : I≠J := fun h => hpq (congrArg forget h)
    exact hsep I hI J hJ hIJ
  · intro p hp q hq hpq
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hq
    have hIJ : I≠J := fun h => hpq (congrArg forget h)
    exact hdisj I hI J hJ hIJ
  · have heq : (G.image forget).sum (fun p : ℝ×ℝ => p.2-p.1) =
        G.sum (fun I : Merging.Interval => I.length) := by
      rw [Finset.sum_image]
      · rfl
      · intro I _hI J _hJ h
        exact hforget h
    rw [heq]
    simpa only [Merging.exponent] using hcost

#print axioms interval_merging_pairs

end Cantor
