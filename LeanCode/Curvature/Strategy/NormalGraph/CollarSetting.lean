import Curvature.Strategy.NormalGraph.DevelopmentSlab
import Curvature.Strategy.NormalGraph.LabelFields
import Curvature.Strategy.NormalGraph.SpaceData

/-!
# The labels of a normalized development

First paragraph of definition `st:fm039-2:reference-collars`. A smooth development over `[0,T]` with
a smooth adapted orthonormal frame is a framed slab, and its parametrization is a framed product.
The differential of the parametrization takes the Cartesian spatial basis to the kernel of the
differential of the clock and the time direction to `nT`, so these four vectors are a basis.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)
open NormalLapse (leaf)
open NormalLapse.Product (G)
open Optical (Lapse.slab)
open Optical.Lapse.Labels (framed push slide)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {T : ℝ} (hT : 0 < T) {g : BilinearField A₄ M} {t : M → ℝ}
    [∀ s : Restart.GraphSlab.interval hT,
      ChartedSpace X (Leaf (Restart.GraphSlab.interval hT).toDomain t s)]
    [∀ s : Restart.GraphSlab.interval hT,
      IsManifold S₃ ∞ (Leaf (Restart.GraphSlab.interval hT).toDomain t s)]

section Bundle

variable {D : MaximalData.{v}} {ι : D.M → M} {F : ℝ × D.M → M}
    (d : Development D A₄ (Restart.GraphSlab.interval hT) g t ι F) (hd : d.Smooth)
    (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A₄ p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0)
    (first : ∀ p, e p 0 = normal A₄ g t p) (smooth : ∀ i, SmoothField A₄ (fun p => e p i))

/-- The framed slab of a smooth development over `[0,T]` and a smooth adapted orthonormal frame. -/
def developmentSlab : Slab.{u} where
  M := M
  g := g
  t := t
  o := d.space.slab.orientation
  τ := T
  positive := hT
  leafCharts := inferInstanceAs (∀ s : Restart.GraphSlab.interval hT,
    ChartedSpace X (Leaf (Restart.GraphSlab.interval hT).toDomain t s))
  leafManifold := inferInstanceAs (∀ s : Restart.GraphSlab.interval hT,
    IsManifold S₃ ∞ (Leaf (Restart.GraphSlab.interval hT).toDomain t s))
  maximal := development_maximal d hd rfl
  frame := e
  orthonormal := orthonormal
  first := first
  smooth := smooth

end Bundle

section Labels

variable {g₀ k₀ : BilinearField S₃ X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    (d : Development H.datum A₄ (Restart.GraphSlab.interval hT) g t ι F) (hd : d.Smooth)

include d hd in
/-- The parametrization of a smooth development with labels in `ℝ³` is a normal product. -/
theorem label_product :
    NormalLapse.Product (V := X) A₄ g (Time.Domain.closedInterval hT) t F :=
  development_product d hd rfl

/-- **Definition** `st:fm039-2:reference-collars`, first paragraph: the leaf diffeomorphisms `X_s`
with inverse the restricted label map, `X₀ = ι₀`, and the pulled back metrics and second forms. -/
theorem collar_labels (s : Restart.GraphSlab.interval hT) :
    let P := label_product hT d hd
    let Φ := d.product.diffeo d.space s
    (∀ x, (Φ x).val = F (s,x)) ∧ (∀ p, Φ.symm p = d.product.label p.val) ∧
    (∀ x, (d.initialMap x).val = ι x) ∧
    G A₄ g F s = inducedField S₃ S₃ Φ (inducedField S₃ A₄
      (inclusion (Restart.GraphSlab.interval hT).toDomain t s) g) ∧
    P.second s = inducedField S₃ S₃ Φ (d.space.spacelike s).k ∧
    ∀ x, t (F (s,x)) = s :=
  ⟨fun _ => rfl,d.product.diffeo_symm_apply d.space s,d.initial_val,
    d.product.metric_pullback d.space s,d.product.second_pullback d.space s,
    d.product.level s s.property⟩

variable (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A₄ p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0)
    (first : ∀ p, e p 0 = normal A₄ g t p) (smooth : ∀ i, SmoothField A₄ (fun p => e p i))

/-- The framed product of a development with labels in `ℝ³`. -/
def labelProduct : Optical.Lapse.Framed T :=
  framed (label_product hT d hd)
    (developmentSlab hT d hd e orthonormal first smooth).setting

/-- **Definition** `st:fm039-2:reference-collars`, first paragraph: the differential of the
parametrization at a point of `[0,T] × ℝ³`. The spatial part is injective with image `ker dt`. The
time direction goes to `nT` also by one-sided derivatives at the caps, and its clock differential is
one. The four columns are a basis, `T = n⁻¹∂_t` in the labels, and the frame is pulled back. -/
theorem collar_basis {z : Bel.ChartPoint} (hz : z ∈ Lapse.slab T) :
    let B := labelProduct hT d hd e orthonormal first smooth
    let dF := push A₄ g t F z
    (∀ v, dF (0,v) = mfderiv S₃ A₄ (leaf F z.1) z.2 v) ∧
    Function.Injective (mfderiv S₃ A₄ (leaf F z.1) z.2) ∧
    LinearMap.range (mfderiv S₃ A₄ (leaf F z.1) z.2).toLinearMap =
      LinearMap.ker (mvfderiv A₄ t (F z)).toLinearMap ∧
    dF (1,0) = lapse A₄ g t (F z) • normal A₄ g t (F z) ∧
    (∀ a, F z ∈ (extChartAt A₄ a).source → HasDerivWithinAt
      (fun r => extChartAt A₄ a (F (r,z.2))) (chartD A₄ a (F z) (dF (1,0))) (Icc 0 T) z.1) ∧
    mvfderiv A₄ t (F z) (dF (1,0)) = 1 ∧ Function.Bijective dF ∧
    B.n z = lapse A₄ g t (F z) ∧ B.T z = ((B.n z)⁻¹,0) ∧ (∀ i, dF (B.e i z) = e (F z) i) ∧
    (∀ u v, B.metric z u v = g (F z) (dF u) (dF v)) ∧
    ∀ u v, B.k z u v = (label_product hT d hd).second z.1 z.2 u v := by
  have P := label_product hT d hd
  have hs : z.1 ∈ (Time.Domain.closedInterval hT).carrier := hz.1
  have h₁ : push A₄ g t F z (1,0) = normalVelocity A₄ g t (F z) := by
    rw [Optical.Lapse.Labels.push_apply,one_smul,map_zero,add_zero]
  refine ⟨fun v => ?_,P.leaf_injective hs z.2,?_,h₁,fun a ha => ?_,?_,
    Optical.Lapse.Labels.push_bijective P hz,rfl,rfl,Optical.Lapse.Labels.frame_push P hz,
    Optical.Lapse.Labels.metric_push P hz,fun u v => ?_⟩
  · rw [Optical.Lapse.Labels.push_apply,zero_smul,zero_add]
    rfl
  · exact (label_level P ⟨z.1,hs⟩).tangent P.metric.toSmoothMetric P.clock P.timelike
      P.dimension z.2
  · rw [h₁]
    exact P.velocity z.1 hs z.2 a ha
  · rw [h₁]
    exact P.metric.toSmoothMetric.normalVelocity_clock (P.timelike _)
  · exact ((labelProduct hT d hd e orthonormal first smooth).product_k z u v).symm.trans
      (congrArg (fun κ : X →L[ℝ] X →L[ℝ] ℝ => κ u v)
        (second_label (developmentSlab hT d hd e orthonormal first smooth) P hz))

end Labels

end Curvature.Strategy.NormalGraph
