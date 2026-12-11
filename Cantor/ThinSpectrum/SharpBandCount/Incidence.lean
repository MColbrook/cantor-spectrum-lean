module

public import Cantor.ThinSpectrum.SharpBandCount.Bands
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod

/-! # Counting genuine band endpoints, including closed gaps

Every interior endpoint costs one spectral dimension. If two bands share it,
Fermat's theorem makes it stationary, so it costs two. At most two endpoint
incidences lie outside a closed energy window met by every band.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open Set
open scoped BigOperators

variable {f : ℝ→ℝ}

def endpointValue (p : FloquetBand f×Fin 2) : ℝ := p.1.endpoint p.2

def bandCapacity (f : ℝ→ℝ) (e : ℝ) : ℕ := if deriv f e=0 then 2 else 1

theorem stationary_of_two_endpoints (b c : FloquetBand f) (i j : Fin 2)
    (he : b.endpoint i=c.endpoint j) (hij : i≠j) : deriv f (b.endpoint i)=0 := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change b.left=c.right at he
    change deriv f b.left=0
    rw [he]
    exact c.stationary_of_adjacent b he.symm
  · exact b.stationary_of_adjacent c he
  · exact False.elim (hij rfl)

theorem endpoint_fiber_tag_injective (S : Finset (FloquetBand f×Fin 2)) (e : ℝ) :
    Set.InjOn Prod.snd (↑(S.filter (fun p=>endpointValue p=e)) : Set (FloquetBand f×Fin 2)) := by
  intro p hp q hq htag
  have hpv := (Finset.mem_filter.mp hp).2
  have hqv := (Finset.mem_filter.mp hq).2
  change p.1.endpoint p.2=e at hpv
  change q.1.endpoint q.2=e at hqv
  apply Prod.ext
  · apply FloquetBand.endpoint_injective p.2
    change p.1.endpoint p.2=q.1.endpoint p.2
    rw [htag] at hpv
    rw [htag]
    exact hpv.trans hqv.symm
  · exact htag

theorem endpoint_fiber_card_le_two (S : Finset (FloquetBand f×Fin 2)) (e : ℝ) :
    (S.filter (fun p=>endpointValue p=e)).card≤2 := by
  classical
  calc
    _ = ((S.filter (fun p=>endpointValue p=e)).image Prod.snd).card :=
      (Finset.card_image_of_injOn (endpoint_fiber_tag_injective S e)).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by simp

theorem endpoint_fiber_card_le_capacity (S : Finset (FloquetBand f×Fin 2)) (e : ℝ) :
    (S.filter (fun p=>endpointValue p=e)).card≤bandCapacity f e := by
  classical
  by_cases hstat : deriv f e=0
  · simpa only [bandCapacity,hstat,ite_true] using endpoint_fiber_card_le_two S e
  · simp only [bandCapacity,hstat,ite_false]
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hpv := (Finset.mem_filter.mp hp).2
    have hqv := (Finset.mem_filter.mp hq).2
    by_cases htag : p.2=q.2
    · apply endpoint_fiber_tag_injective S e hp hq htag
    · have hzero := stationary_of_two_endpoints p.1 q.1 p.2 q.2 (hpv.trans hqv.symm) htag
      change deriv f (endpointValue p)=0 at hzero
      rw [hpv] at hzero
      exact False.elim (hstat hzero)

theorem band_eq_of_left_below_window {R : ℝ} {b c : FloquetBand f}
    (hb : b.MeetsWindow R) (hc : c.MeetsWindow R) (hbl : b.left< -R) (hcl : c.left< -R) : b=c := by
  let x := (max b.left c.left+(-R))/2
  have hm : max b.left c.left< -R := max_lt hbl hcl
  have hbr := FloquetBand.window_right_ge hb
  have hcr := FloquetBand.window_right_ge hc
  apply FloquetBand.eq_of_open_overlap (x:=x)
  · constructor <;> dsimp [x] <;> linarith [le_max_left b.left c.left]
  · constructor <;> dsimp [x] <;> linarith [le_max_right b.left c.left]

theorem band_eq_of_right_above_window {R : ℝ} {b c : FloquetBand f}
    (hb : b.MeetsWindow R) (hc : c.MeetsWindow R) (hbr : R<b.right) (hcr : R<c.right) : b=c := by
  let x := (R+min b.right c.right)/2
  have hm : R<min b.right c.right := lt_min hbr hcr
  have hbl := FloquetBand.window_left_le hb
  have hcl := FloquetBand.window_left_le hc
  apply FloquetBand.eq_of_open_overlap (x:=x)
  · constructor <;> dsimp [x] <;> linarith [min_le_left b.right c.right]
  · constructor <;> dsimp [x] <;> linarith [min_le_right b.right c.right]

theorem outside_endpoints_card_le_two (R : ℝ) (F : Finset (FloquetBand f))
    (hF : ∀ b∈F,b.MeetsWindow R) :
    ((F.product (Finset.univ : Finset (Fin 2))).filter
      (fun p=>endpointValue p∉Icc (-R) R)).card≤2 := by
  classical
  let S := (F.product (Finset.univ : Finset (Fin 2))).filter
    (fun p=>endpointValue p∉Icc (-R) R)
  have hinj : Set.InjOn Prod.snd (↑S : Set (FloquetBand f×Fin 2)) := by
    intro p hp q hq htag
    obtain ⟨hpF,hpout⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqF,hqout⟩ := Finset.mem_filter.mp hq
    have hpm := hF p.1 (Finset.mem_product.mp hpF).1
    have hqm := hF q.1 (Finset.mem_product.mp hqF).1
    apply Prod.ext
    · rcases p with ⟨b,i⟩
      rcases q with ⟨c,j⟩
      dsimp only at htag
      subst j
      fin_cases i
      · apply band_eq_of_left_below_window hpm hqm
        · have hb := FloquetBand.window_left_le hpm
          change b.left∉Icc (-R) R at hpout
          exact lt_of_not_ge (fun h=>hpout ⟨h,hb⟩)
        · have hc := FloquetBand.window_left_le hqm
          change c.left∉Icc (-R) R at hqout
          exact lt_of_not_ge (fun h=>hqout ⟨h,hc⟩)
      · apply band_eq_of_right_above_window hpm hqm
        · have hb := FloquetBand.window_right_ge hpm
          change b.right∉Icc (-R) R at hpout
          exact lt_of_not_ge (fun h=>hpout ⟨hb,h⟩)
        · have hc := FloquetBand.window_right_ge hqm
          change c.right∉Icc (-R) R at hqout
          exact lt_of_not_ge (fun h=>hqout ⟨hc,h⟩)
    · exact htag
  calc
    S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by simp

theorem band_endpoint_budget (R : ℝ) (F : Finset (FloquetBand f))
    (hF : ∀ b∈F,b.MeetsWindow R) :
    ∃ E : Finset ℝ,(∀ e∈E,e∈Icc (-R) R ∧ |f e|=2) ∧
      2*F.card≤(∑ e : E,bandCapacity f e.val)+2 := by
  classical
  let I := F.product (Finset.univ : Finset (Fin 2))
  let inside := I.filter (fun p=>endpointValue p∈Icc (-R) R)
  let outside := I.filter (fun p=>endpointValue p∉Icc (-R) R)
  let E := inside.image endpointValue
  have hE : ∀ e∈E,e∈Icc (-R) R ∧ |f e|=2 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    exact ⟨(Finset.mem_filter.mp hp).2,p.1.endpoint_edge p.2⟩
  have hcover : inside⊆(Finset.univ : Finset E).biUnion (fun e=>I.filter (fun p=>endpointValue p=e.val)) := by
    intro p hp
    have he : endpointValue p∈E := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨⟨endpointValue p,he⟩,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,rfl⟩⟩
  have hin : inside.card≤∑ e : E,bandCapacity f e.val := by
    exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun e he=>endpoint_fiber_card_le_capacity I e.val)))
  have hout : outside.card≤2 := outside_endpoints_card_le_two R F hF
  have hi : I⊆inside∪outside := by
    intro p hp
    by_cases h : endpointValue p∈Icc (-R) R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩)
  have hcard : I.card=2*F.card := by
    change (F×ˢ (Finset.univ : Finset (Fin 2))).card=2*F.card
    rw [Finset.card_product]
    simp [Nat.mul_comm]
  refine ⟨E,hE,?_⟩
  rw [←hcard]
  exact (Finset.card_le_card hi).trans ((Finset.card_union_le inside outside).trans (Nat.add_le_add hin hout))

#print axioms endpoint_fiber_card_le_capacity
#print axioms outside_endpoints_card_le_two
#print axioms band_endpoint_budget

end Cantor.ThinSpectrum.SharpBandCount
