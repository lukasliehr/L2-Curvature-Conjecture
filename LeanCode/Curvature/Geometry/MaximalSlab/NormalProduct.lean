import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Geometry.MaximalSlab.Flow
import Curvature.Geometry.MaximalSlab.Geometry
import Curvature.Geometry.NormalLapse
import Curvature.Geometry.Temporal.ProperTime
import Curvature.Geometry.TimeCut.LeafGeometry

/-!
# Normal products of maximal slabs

Lemma `st:fm181-2:normal-product`. The flow along the normal velocity from any leaf is
the normal product of the slab. Maximality of the leaves passes to the product, hence
the pulled-back volumes do not depend on the time, and the derivative of the unit normal
along itself is the leaf gradient of the logarithm of the lapse, up to the faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o) [T2Space M] (c : J)

include h

theorem normal_record : NormalLapse.Product (V := X) A g J t (h.product c) :=
  (h.product_result c).2.1

theorem product_flow (s : J) (z : Leaf J t c) : h.product c (s,z) = (h.flow c s z).val := rfl

theorem product_leaf (s : J) : NormalLapse.leaf (h.product s) s = inclusion J t s :=
  funext (h.product_result s).2.2.1

/-- The leaves of the product are maximal. -/
theorem normal_maximal : (h.normal_record c).Maximal := fun r x =>
  ((h.parametrization c).mean_leaf h.space r x).trans ((h.level r).maximal _)

/-- The derivative of the normal along itself, at every point and at the faces. -/
theorem normal_acceleration (s : J) (p : Leaf J t s) :
    h.metric.toSmoothMetric.vectorDerivative (normal A g t) p.val (normal A g t p.val) =
      mfderiv S A (inclusion J t s) p (acceleration (g := g) s p) := by
  have hp : h.product s (s,p) = p.val := (h.product_result s).2.2.1 p
  have hl := h.product_leaf s
  have hn : lapse A g t p.val ≠ 0 := (h.slab.lapse_pos _).ne'
  have h₁ := (h.normal_record s).acceleration s.property p
  have h₂ := (h.parametrization s).lapse_gradient_log h.space s.property p
  have hm : NormalLapse.Product.G A g (h.product s) s = inducedField S A (inclusion J t s) g := by
    rw [NormalLapse.Product.G,hl]
  have hf : NormalLapse.Product.n A g t (h.product s) s = fun q : Leaf J t s => lapse A g t q.val :=
    funext fun q => congrArg (lapse A g t) ((h.product_result s).2.2.1 q)
  change gradient S (NormalLapse.Product.G A g (h.product s) s)
    (fun q => Real.log (NormalLapse.Product.n A g t (h.product s) s q)) p =
      (lapse A g t (h.product s (s,p)))⁻¹ •
        gradient S (NormalLapse.Product.G A g (h.product s) s) (NormalLapse.Product.n A g t (h.product s) s) p at h₂
  rw [hm,hf,hp] at h₂
  rw [hm,hf,hl] at h₁
  rw [acceleration,h₂,map_smul]
  erw [hp,normalVelocity,map_smul] at h₁
  rw [← h₁]
  exact (inv_smul_smul₀ hn _).symm

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local instance leafCountable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem base_volume : (h.normal_record c).measure b₃ c = h.volume c := by
  have he {u v : BilinearField S (Leaf J t c)} (hu : IsRiemannian S u) (hv : IsRiemannian S v)
      (h : u = v) : volumeMeasure hu = volumeMeasure hv := by subst v; rfl
  exact he ((h.normal_record c).slice_metric c.property) (h.level c).spatial
    (congrArg (fun j => inducedField S A j g) (h.product_leaf c))

/-- The flow preserves the leaf volumes. -/
theorem flow_volume (s : J) : MeasurePreserving (h.flow c s) (h.volume c) (h.volume s) := by
  let P := h.normal_record c
  have h₀ : P.measure b₃ c = h.volume c := h.base_volume c
  rw [← h₀,show P.measure b₃ c = P.measure b₃ s from P.volume_eq b₃ (h.normal_maximal c) c s]
  exact IsometricPullback.measure_preserving (h.flow c s) (P.slice_metric s.property)
    (h.level s).spatial ((h.parametrization c).metric_pullback h.space s).symm b₃

/-- The pulled-back volumes are independent of the time. -/
theorem flow_comap (s : J) : (h.volume s).comap (h.flow c s) = h.volume c := by
  rw [← (h.flow_volume c s).map_eq]
  exact (h.flow c s).toHomeomorph.measurableEmbedding.comap_map _

/-- The spacetime volume is `n ds dμ_s`, also in the product based at any leaf. -/
theorem volume_product : h.spaceVolume =
      (h.slab.joint b₃).withDensity (fun p => ENNReal.ofReal (lapse A g t p)) ∧
    h.spaceVolume = ((((MeasureTheory.volume : Measure ℝ).restrict J.carrier).prod (h.volume c)).map (h.product c)).withDensity
      (fun p => ENNReal.ofReal (lapse A g t p)) := by
  have h₁ := h.slab.dV_eq_withDensity (EuclideanSpace.basisFun (Fin 4) ℝ) b₃
  refine ⟨h₁,?_⟩
  rw [← h.base_volume c]
  exact (h.normal_record c).spacetime_volume (EuclideanSpace.basisFun (Fin 4) ℝ) b₃
    (h.normal_maximal c) c

end Curvature.MaximalSlab
