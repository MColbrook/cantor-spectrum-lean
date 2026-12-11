module

public import Cantor.EuclideanTensor.ProductAction
public import Cantor.Operators.SchwartzCore

/-!
# The full H² pure-product graph

Actual Schwartz graph approximation in each factor and closedness of the
genuine Euclidean Schrödinger graph extend the product action to every pair
of H²-domain factors. No core or intertwining hypothesis is introduced.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open MeasureTheory Cantor.Operators Filter Topology
open scoped SchwartzMap Laplacian BoundedContinuousFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem schrodinger_schwartzProduct (V : E→ᵇℝ) (W : F→ᵇℝ)
    (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    schrodinger (separatedPotential V W)
      ⟨(schwartzProduct f g).toLp 2 volume,schwartz_mem_h2Domain _ _⟩=
      l2Product E F (schrodinger V ⟨f.toLp 2 volume,schwartz_mem_h2Domain _ _⟩)
        (g.toLp 2 volume)+
      l2Product E F (f.toLp 2 volume)
        (schrodinger W ⟨g.toLp 2 volume,schwartz_mem_h2Domain _ _⟩) := by
  change freeLaplacian (EuclideanProd E F)
      ⟨(schwartzProduct f g).toLp 2 volume,schwartz_mem_h2Domain _ _⟩+
      potentialOp (separatedPotential V W) ((schwartzProduct f g).toLp 2 volume)=
    l2Product E F (freeLaplacian E ⟨f.toLp 2 volume,schwartz_mem_h2Domain _ _⟩+
      potentialOp V (f.toLp 2 volume)) (g.toLp 2 volume)+
    l2Product E F (f.toLp 2 volume)
      (freeLaplacian F ⟨g.toLp 2 volume,schwartz_mem_h2Domain _ _⟩+
        potentialOp W (g.toLp 2 volume))
  rw [freeLaplacian_schwartzProduct,schwartzProduct_toLp,
    potentialOp_l2Product,l2Product_add_left,l2Product_add_right]
  abel

theorem schrodinger_l2Product_graph (V : E→ᵇℝ) (W : F→ᵇℝ)
    (f : (schrodinger V).domain) (g : (schrodinger W).domain) :
    (l2Product E F f.1 g.1,
      l2Product E F (schrodinger V f) g.1+l2Product E F f.1 (schrodinger W g)) ∈
      (schrodinger (separatedPotential V W)).graph := by
  obtain ⟨phi,hphi,hAphi⟩ := exists_schwartz_graph_approximation E V f
  obtain ⟨psi,hpsi,hBpsi⟩ := exists_schwartz_graph_approximation F W g
  have hseq := (tendsto_l2Product hphi hpsi).prodMk_nhds
    ((tendsto_l2Product hAphi hpsi).add (tendsto_l2Product hphi hBpsi))
  apply (schrodinger_isClosed (EuclideanProd E F) (separatedPotential V W)).mem_of_tendsto hseq
  apply Filter.Eventually.of_forall
  intro n
  have hmem := (schrodinger (separatedPotential V W)).mem_graph
    ⟨(schwartzProduct (phi n) (psi n)).toLp 2 volume,schwartz_mem_h2Domain _ _⟩
  rw [schrodinger_schwartzProduct] at hmem
  change ((schwartzProduct (phi n) (psi n)).toLp 2 volume,_) ∈ _ at hmem
  rw [schwartzProduct_toLp] at hmem
  exact hmem

#print axioms schrodinger_schwartzProduct
#print axioms schrodinger_l2Product_graph

end Cantor.EuclideanTensor
