module

public import Cantor.InverseSpectral.Comb.Truncations
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Finset.Option
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # A genuine finite exhaustion of arbitrary countable slit data

Finite/empty families and arbitrary countable position sets are included.
The exhaustion makes no assumption that the horizontal slit coordinates can
be put in increasing natural order. The actual decreasing comb domains
intersect to the full domain and exclude every exterior point eventually.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Filter
open scoped Topology BigOperators

def slitExhaustion (J : Type*) [Countable J] (n : ℕ) : Finset J := by
  classical
  letI : Encodable J := Encodable.ofCountable J
  exact (Finset.range n).biUnion (fun k => (Encodable.decode (α:=J) k).toFinset)

theorem slitExhaustion_monotone (J : Type*) [Countable J] : Monotone (slitExhaustion J) := by
  classical
  letI : Encodable J := Encodable.ofCountable J
  intro m n hmn j hj
  change j∈(Finset.range m).biUnion (fun k => (Encodable.decode (α:=J) k).toFinset) at hj
  change j∈(Finset.range n).biUnion (fun k => (Encodable.decode (α:=J) k).toFinset)
  obtain ⟨k,hk,hj⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨k,Finset.range_mono hmn hk,hj⟩

theorem exists_mem_slitExhaustion (J : Type*) [Countable J] (j : J) :
    ∃ n : ℕ, j∈slitExhaustion J n := by
  classical
  letI : Encodable J := Encodable.ofCountable J
  refine ⟨Encodable.encode j+1,?_⟩
  change j∈(Finset.range (Encodable.encode j+1)).biUnion
    (fun k => (Encodable.decode (α:=J) k).toFinset)
  exact Finset.mem_biUnion.mpr ⟨Encodable.encode j,by simp,by simp⟩

theorem slitExhaustion_tendsto (J : Type*) [Countable J] :
    Tendsto (slitExhaustion J) atTop atTop :=
  (slitExhaustion_monotone J).tendsto_atTop_finset (exists_mem_slitExhaustion J)

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem iInter_exhausted_domain :
    (⋂ n : ℕ, (D.truncate (slitExhaustion J n)).domain)=D.domain := by
  ext z
  constructor
  · intro hz
    have hzero := mem_iInter.mp hz 0
    refine ⟨hzero.1,hzero.2.1,?_⟩
    intro j hj
    obtain ⟨n,hjn⟩ := exists_mem_slitExhaustion J j
    exact (mem_iInter.mp hz n).2.2 ⟨j,hjn⟩ hj
  · intro hz
    exact mem_iInter.mpr (fun n => D.domain_subset_truncate _ hz)

theorem eventually_excluded_of_not_mem {z : ℂ} (hz : z∉D.domain) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → z∉(D.truncate (slitExhaustion J n)).domain := by
  classical
  have hex : ∃ N : ℕ, z∉(D.truncate (slitExhaustion J N)).domain := by
    by_contra hnone
    apply hz
    rw [← D.iInter_exhausted_domain]
    exact mem_iInter.mpr (fun n => by
      by_contra hn
      exact hnone ⟨n,hn⟩)
  obtain ⟨N,hN⟩ := hex
  exact ⟨N,fun n hn hzN => hN
    (D.truncate_domain_antitone (slitExhaustion_monotone J hn) hzN)⟩

theorem tendsto_exhausted_height_sum :
    Tendsto (fun n : ℕ => ∑ j∈slitExhaustion J n, D.height j) atTop
      (𝓝 (∑' j, D.height j)) := by
  have hs : Tendsto (fun F : Finset J => ∑ j∈F, D.height j) atTop
      (𝓝 (∑' j, D.height j)) := D.height_summable.hasSum
  simpa only [Function.comp_apply] using! hs.comp (slitExhaustion_tendsto J)

#print axioms iInter_exhausted_domain
#print axioms eventually_excluded_of_not_mem
#print axioms tendsto_exhausted_height_sum

end Data

#print axioms slitExhaustion_monotone
#print axioms exists_mem_slitExhaustion
#print axioms slitExhaustion_tendsto

end Cantor.InverseSpectral.Comb
