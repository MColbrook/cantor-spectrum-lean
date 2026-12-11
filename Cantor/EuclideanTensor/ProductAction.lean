module

public import Cantor.EuclideanTensor.SchwartzProduct
public import Cantor.Operators.FreeSelfAdjoint

/-!
# Genuine separated-potential product action

The potential is the actual sum V(x)+W(y). Its multiplication operator and
the Schwartz-domain differential action are proved to split under the actual
L² tensor identification.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open MeasureTheory Cantor.Operators Filter Topology
open scoped SchwartzMap Laplacian BoundedContinuousFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem continuous_l2Product : Continuous fun p : L2Space E×L2Space F =>
    l2Product E F p.1 p.2 := by
  have h : Continuous fun p : L2Space E×L2Space F => Lp.prodMulL ℂ p.1 p.2 :=
    ((Lp.prodMulL ℂ).continuous.comp continuous_fst).clm_apply continuous_snd
  exact (productL2Equiv E F).continuous.comp (by simpa only [Lp.prodMulL_apply] using h)

theorem tendsto_l2Product {ι : Type*} {l : Filter ι} {f : ι→L2Space E}
    {g : ι→L2Space F} {a : L2Space E} {b : L2Space F}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun n=>l2Product E F (f n) (g n)) l (𝓝 (l2Product E F a b)) :=
  continuous_l2Product.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

@[simp] theorem l2Product_add_left (f h : L2Space E) (g : L2Space F) :
    l2Product E F (f+h) g=l2Product E F f g+l2Product E F h g := by
  simp [l2Product,Lp.prodMul_add_left]

@[simp] theorem l2Product_add_right (f : L2Space E) (g h : L2Space F) :
    l2Product E F f (g+h)=l2Product E F f g+l2Product E F f h := by
  simp [l2Product,Lp.prodMul_add_right]

@[simp] theorem l2Product_neg_left (f : L2Space E) (g : L2Space F) :
    l2Product E F (-f) g= -l2Product E F f g := by
  calc l2Product E F (-f) g=l2Product E F ((-1:ℂ) • f) g := by rw [neg_one_smul]
       _=(-1:ℂ) • l2Product E F f g := by
         simp only [l2Product,Lp.prodMul_smul_left,map_smul]
       _= -l2Product E F f g := neg_one_smul _ _

@[simp] theorem l2Product_neg_right (f : L2Space E) (g : L2Space F) :
    l2Product E F f (-g)= -l2Product E F f g := by
  calc l2Product E F f (-g)=l2Product E F f ((-1:ℂ) • g) := by rw [neg_one_smul]
       _=(-1:ℂ) • l2Product E F f g := by
         simp only [l2Product,Lp.prodMul_smul_right,map_smul]
       _= -l2Product E F f g := neg_one_smul _ _

def separatedPotential (V : E→ᵇℝ) (W : F→ᵇℝ) : EuclideanProd E F→ᵇℝ :=
  V.compContinuous ⟨WithLp.fst,WithLp.continuous_fst 2 E F⟩+
    W.compContinuous ⟨WithLp.snd,WithLp.continuous_snd 2 E F⟩

@[simp] theorem separatedPotential_apply (V : E→ᵇℝ) (W : F→ᵇℝ)
    (p : EuclideanProd E F) : separatedPotential V W p=V p.fst+W p.snd := rfl

theorem ae_fst_of_ae {A : Type*} {f g : E→A} (h : f=ᵐ[volume]g) :
    (fun p : EuclideanProd E F=>f p.fst)=ᵐ[volume]fun p=>g p.fst := by
  have hp : ∀ᵐ p : E×F ∂(volume.prod volume), f p.1=g p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=(volume:Measure F))).tendsto_ae h
  exact (volumePreserving_ofLp E F).quasiMeasurePreserving.tendsto_ae hp

theorem ae_snd_of_ae {A : Type*} {f g : F→A} (h : f=ᵐ[volume]g) :
    (fun p : EuclideanProd E F=>f p.snd)=ᵐ[volume]fun p=>g p.snd := by
  have hp : ∀ᵐ p : E×F ∂(volume.prod volume), f p.2=g p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure E)) (ν:=volume)).tendsto_ae h
  exact (volumePreserving_ofLp E F).quasiMeasurePreserving.tendsto_ae hp

theorem potentialOp_l2Product (V : E→ᵇℝ) (W : F→ᵇℝ)
    (f : L2Space E) (g : L2Space F) :
    potentialOp (separatedPotential V W) (l2Product E F f g)=
      l2Product E F (potentialOp V f) g+l2Product E F f (potentialOp W g) := by
  apply Lp.ext
  filter_upwards [potentialOp_ae (separatedPotential V W) (l2Product E F f g),
    l2Product_ae E F f g,l2Product_ae E F (potentialOp V f) g,
    l2Product_ae E F f (potentialOp W g),
    ae_fst_of_ae (F:=F) (potentialOp_ae V f),
    ae_snd_of_ae (E:=E) (potentialOp_ae W g),
    Lp.coeFn_add (l2Product E F (potentialOp V f) g)
      (l2Product E F f (potentialOp W g))] with p ha hb hc hd he hf hg
  rw [ha,hb,hg,Pi.add_apply,hc,hd,he,hf,separatedPotential_apply,Complex.ofReal_add]
  ring

theorem freeLaplacian_schwartzProduct (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) :
    freeLaplacian (EuclideanProd E F)
      ⟨(schwartzProduct f g).toLp 2 volume,schwartz_mem_h2Domain _ _⟩=
      l2Product E F (freeLaplacian E ⟨f.toLp 2 volume,schwartz_mem_h2Domain _ _⟩)
        (g.toLp 2 volume)+
      l2Product E F (f.toLp 2 volume)
        (freeLaplacian F ⟨g.toLp 2 volume,schwartz_mem_h2Domain _ _⟩) := by
  rw [freeLaplacian_schwartz,laplacian_schwartzProduct,
    freeLaplacian_schwartz,freeLaplacian_schwartz]
  rw [show (schwartzProduct (Δ f) g+schwartzProduct f (Δ g)).toLp 2 volume=
    (schwartzProduct (Δ f) g).toLp 2 volume+(schwartzProduct f (Δ g)).toLp 2 volume from
      map_add (SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure (EuclideanProd E F))) _ _]
  simp only [SchwartzMap.toLpCLM_apply,schwartzProduct_toLp,neg_add,
    l2Product_neg_left,l2Product_neg_right]

#print axioms potentialOp_l2Product
#print axioms freeLaplacian_schwartzProduct

end Cantor.EuclideanTensor
