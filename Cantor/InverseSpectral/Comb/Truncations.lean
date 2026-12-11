module

public import Cantor.InverseSpectral.Comb.RiemannMaps

/-! # Finite comb truncations retain the exact slit coordinates

The finite subfamily keeps every retained horizontal position and height.
Its domain contains the full comb, is antitone in the finite family, and
the intersection of all truncations is the actual full domain. Genuine
normalized Riemann maps are constructed with any common interior base point.
No assertion of convergence or of the spectral normalization at infinity is
made in this finite-truncation foundation.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb.Data

open Set TauCeti
open scoped BigOperators

variable {J : Type*} (D : Comb.Data J)

def truncate (F : Finset J) : Comb.Data F where
  position j := D.position j.val
  height j := D.height j.val
  position_pos j := D.position_pos j.val
  position_injective := fun i j heq => Subtype.ext (D.position_injective heq)
  height_nonneg j := D.height_nonneg j.val
  height_summable := (hasSum_fintype _).summable

@[simp] theorem truncate_position (F : Finset J) (j : F) :
    (D.truncate F).position j=D.position j.val := rfl

@[simp] theorem truncate_height (F : Finset J) (j : F) :
    (D.truncate F).height j=D.height j.val := rfl

theorem domain_subset_truncate (F : Finset J) : D.domain⊆(D.truncate F).domain := by
  intro z hz
  exact ⟨hz.1,hz.2.1,fun j => hz.2.2 j.val⟩

theorem truncate_domain_antitone : Antitone (fun F : Finset J => (D.truncate F).domain) := by
  intro F G hFG z hz
  refine ⟨hz.1,hz.2.1,?_⟩
  intro j hj
  exact hz.2.2 ⟨j.val,hFG j.property⟩ hj

theorem iInter_truncate_domain :
    (⋂ F : Finset J, (D.truncate F).domain)=D.domain := by
  classical
  ext z
  constructor
  · intro hz
    have hzero := mem_iInter.mp hz (∅ : Finset J)
    refine ⟨hzero.1,hzero.2.1,?_⟩
    intro j hj
    have hsingle := mem_iInter.mp hz ({j}:Finset J)
    exact hsingle.2.2 ⟨j,Finset.mem_singleton_self j⟩ hj
  · intro hz
    exact mem_iInter.mpr (fun F => D.domain_subset_truncate F hz)

theorem total_height_truncate_le (F : Finset J) :
    (∑' j : F, (D.truncate F).height j)≤∑' j, D.height j := by
  have h := D.height_summable.sum_le_tsum F (fun j _ => D.height_nonneg j)
  simpa only [truncate,tsum_fintype,Finset.sum_coe_sort] using h

theorem exists_normalized_truncation_family {z0 : ℂ} (hz0 : z0∈D.domain) :
    ∃ f : (Finset J)→ℂ→ℂ, ∀ F,
      IsNormalizedRiemannMapOn (f F) (D.truncate F).domain z0 := by
  choose f hf using fun F : Finset J =>
    (D.truncate F).exists_normalized_map (D.domain_subset_truncate F hz0)
  exact ⟨f,hf⟩

#print axioms truncate
#print axioms domain_subset_truncate
#print axioms truncate_domain_antitone
#print axioms iInter_truncate_domain
#print axioms total_height_truncate_le
#print axioms exists_normalized_truncation_family

end Cantor.InverseSpectral.Comb.Data
