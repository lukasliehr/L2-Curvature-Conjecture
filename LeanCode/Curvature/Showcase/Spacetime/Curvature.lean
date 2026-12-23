import Curvature.Introduction.Propagation.Observer
import Curvature.Showcase.Coordinates.Norm
import Curvature.Showcase.Data.Volume
import Curvature.Showcase.Spacetime.Patch

/-!
# The curvature norms of the slices in product coordinates

At every time and label the squared length of the covariant derivatives of the Riemann tensor, taken
from the coordinate formulas of the showcase and the matrix of `n² dt² + γ`, is the squared observer
length of the ambient curvature jet at the corresponding point of the leaf. The labels are isometric
to the leaf, so the `L²` norms agree. All identities include the two caps.
-/

open Set Filter MeasureTheory Module Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

namespace Represents

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ) (ht : SmoothScalar I t) (hT : 0 < T)

include R ht hT in
/-- The squared length of the curvature jets at a point, in any chart of the maximal atlas. -/
theorem curvature_point {φ : OpenPartialHomeomorph S E3}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘₃ ∞ S) (s : J) {x : S} (hx : x ∈ φ.source) (j : ℕ) :
    normSq (.fromBlocks (.of fun _ _ => n s x ^ 2) 0 0 (comp φ (γ s).inner (φ x)))
        ((spacetimeMetric n γ T φ).nablas (spacetimeMetric n γ T φ).Riem j (s.val, φ x)) =
      h.observerQ s j (P.map s x) := by
  have hs : s.val ∈ Icc 0 T := R.carrier ▸ s.property
  obtain ⟨C, hC⟩ := R.exists_patch ht hφ hs hx
  have hm : (s.val, φ x) ∈ (spacetimeMetric n γ T φ).U ∩ C.W := ⟨⟨hs, φ.map_source hx⟩, hC⟩
  obtain ⟨e, he⟩ := C.push_invertible s.property hx hC
  let b : Basis (Fin 1 ⊕ Fin 3) ℝ (TangentSpace I (F (s.val, x))) :=
    productBasis.map e.toLinearEquiv
  have hb (i : Fin 1 ⊕ Fin 3) : b i = C.push s.val x (productBasis i) :=
    DFunLike.congr_fun he (productBasis i)
  have hn : C.n (s.val, φ x) = n s x := by
    rw [C.lapse s.val s.property x hx hC, ← R.lapse s.val hs x]
    rfl
  have hh (i k : Fin 3) : C.h (s.val, φ x) (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1) = comp φ (γ s).inner (φ x) i k := by
    rw [C.spatial s.val s.property x hx hC, comp_apply, ← R.metric s.val hs]
    simp only [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hN (i k : Fin 1 ⊕ Fin 3) :
      Matrix.fromBlocks (.of fun _ _ => n s x ^ 2) 0 0 (comp φ (γ s).inner (φ x)) i k =
        g (F (s.val, x)) (b i) (b k) + 2 * g (F (s.val, x)) (b i) (normal I g t (F (s.val, x))) *
          g (F (s.val, x)) (b k) (normal I g t (F (s.val, x))) := by
    have hf := C.form_push s.property hx hC (P.smooth_of_clock h ht).1 (productBasis i)
      (productBasis k)
    rw [Observer.form_apply, hn] at hf
    rw [hb, hb]
    refine Eq.trans ?_ hf.symm
    rcases i with i | i <;> rcases k with k | k <;>
      simp only [productBasis_inl, productBasis_inr, map_zero, zero_apply]
    · simp
    · simp
    · simp
    · simp [hh]
  rw [h.observerQ_contract s j (P.map s x) b]
  refine Eq.trans ?_ (normSq_eq_observerSq h.slab.metric.toSmoothMetric
    (normal I g t (F (s.val, x))) j b hN)
  refine congrArg _ (funext fun a => ?_)
  rw [(R.expresses hT C).nablas_Riem hm j a]
  have hj := C.jet_push s.property hx hC h.slab.metric.toSmoothMetric h.atlas j (productBasis ∘ a)
  exact hj.symm.trans (congrArg (h.slab.metric.toSmoothMetric.jet j (F (s.val, x)))
    (funext fun i => (hb (a i)).symm))

variable [SecondCountableTopology S] [SecondCountableTopology M]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace M] [BorelSpace M]
attribute [local instance] Temporal.Space.leaf_countable

omit [T2Space M] in
include R in
/-- The labels with the metric `γ s` are isometric to the leaf, in particular the volumes agree. -/
theorem volume_leaf (s : J) :
    (Harmonic.volumeMeasure (isRiemannian (γ s))).map (P.diffeo h s) = h.volume s := by
  have hs : s.val ∈ Icc 0 T := R.carrier ▸ s.property
  exact IsometricPullback.volume_pushforward (P.diffeo h s) (isRiemannian (γ s))
    (h.slab.slice_metric s) ((P.metric_pullback h s).symm.trans (R.metric s.val hs))
    (EuclideanSpace.basisFun (Fin 3) ℝ)

include R ht hT in
/-- `‖𝐃ʲ𝐑‖` in `L²` of the slice, from the coordinate formulas and in the library. -/
theorem curvature_eq (s : J) (j : ℕ) :
    (L2 (γ s) fun x =>
      let Q := spacetimeMetric n γ T (chartAt E3 x)
      let y := chartAt E3 x x
      normSq (.fromBlocks (.of fun _ _ => n s x ^ 2) 0 0 (comp (chartAt E3 x) (γ s).inner y))
        (Q.nablas Q.Riem j (s.val, y))) = h.observerSize s j := by
  have hm : MeasurableEmbedding (P.diffeo h s) :=
    (P.diffeo h s).toHomeomorph.measurableEmbedding
  rw [L2_eq (γ s) (isRiemannian (γ s)), h.observerSize_integral s j, ← R.volume_leaf s,
    hm.lintegral_map]
  refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun x => congrArg ENNReal.ofReal ?_)
  exact R.curvature_point ht hT (IsManifold.chart_mem_maximalAtlas x) s (mem_chart_source E3 x) j

end Represents
end Curvature.Showcase
