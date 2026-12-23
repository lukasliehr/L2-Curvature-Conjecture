import Curvature.Connection.Setting.Slab
import Curvature.Geometry.Constraints.Spacelike
import Curvature.Geometry.IsometricPullbacks.Metric
import Curvature.Geometry.MaximalSlab.NormalProduct
import Curvature.Strategy.NormalGraph.Parametrization

/-!
# Normal data on a smooth slab

Lemma `st:fe039-1:slab-normal-data`. The clock of a maximal slab, its full leaves and a smooth
normal product give normal data: the metric and the second form in the labels are the pullbacks of
the leaf metric and the leaf second form, and the mean curvature is zero. A smooth adapted frame
gives the framed setting, and every label map is a level of that setting.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)
open NormalLapse (leaf)
open Temporal (Leaf inclusion ambient)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)
    {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {F : ℝ × N → M} (P : NormalLapse.Product (V := X) A g J t F)

include h in
/-- The mean curvature of the label leaves is zero. -/
theorem mean_zero (s : J) (x : N) : (parametrization P).mean h.space s x = 0 :=
  ((parametrization P).mean_leaf h.space s x).trans ((h.level s).maximal _)

include h in
/-- The leaves of every normal product of a maximal slab are maximal. -/
theorem product_maximal : P.Maximal := fun s x => mean_zero h P s x

/-- The square length of the second form in the labels is that of the leaf. -/
theorem normSq_label (s : J) (x : N) :
    Initial.normSq ((parametrization P).riemannian h.space s)
        ((parametrization P).second h.space s) x =
      Initial.normSq (h.level s).spatial (h.spacelike s).k ((parametrization P).map s x) := by
  let Q := parametrization P
  have hf : Tensor.ofFormField (Q.second h.space s) = IsometricPullback.pull (Q.diffeo h.space s)
      (Tensor.ofFormField (h.spacelike s).k) :=
    IsometricPullback.form (Q.diffeo h.space s) (Q.second_pullback h.space s).symm
  unfold Initial.normSq
  rw [hf]
  exact congrArg (· ^ 2) (IsometricPullback.tensorNorm (Q.diffeo h.space s)
    (Q.riemannian h.space s) (h.level s).spatial (Q.metric_pullback h.space s).symm _ x)

include P in
/-- The labels carry the induced data of a maximal hypersurface of the vacuum spacetime. -/
theorem label_vacuum (s : J) :
    DivCurl.MaximalVacuum (E := X) g (leaf F s) (fun x => normal A g t (F (s,x)))
      h.space.slab.orientation :=
  ((parametrization P).spacelike h.space s).maximal_vacuum h.vacuum (mean_zero h P s)

/-- **Lemma** `st:fe039-1:slab-normal-data`. The clock, the full leaves and the normal product are
the normal data `h.space` and `parametrization P`. In the labels, the metric, the second form and
the lapse are the fields `G`, `κ` and `N₀` of the product, `κ` and `G` are the pullbacks of the
leaf fields under the diffeomorphism `X_s`, and `H = 0`. -/
theorem slab_normal_data (s : J) :
    let Q := parametrization P
    Q.metric s = NormalLapse.Product.G A g F s ∧ Q.second h.space s = P.second s ∧
    Q.metric s = inducedField S S (Q.diffeo h.space s) (inducedField S A (inclusion J t s) g) ∧
    Q.second h.space s = inducedField S S (Q.diffeo h.space s) (h.spacelike s).k ∧
    (∀ x, NormalLapse.Product.n A g t F s x = lapse A g t (Q.map s x).val) ∧
    (∀ x, Q.mean h.space s x = 0) ∧
    ∀ x, Initial.normSq (Q.riemannian h.space s) (Q.second h.space s) x =
      Initial.normSq (h.level s).spatial (h.spacelike s).k (Q.map s x) :=
  ⟨rfl,rfl,(parametrization P).metric_pullback h.space s,
    (parametrization P).second_pullback h.space s,fun _ => rfl,mean_zero h P s,normSq_label h P s⟩

omit [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
include P in
/-- The label map at a fixed time is a level of the connection setting. -/
theorem label_level (s : J) : Connection.Level A S t s (leaf F s) where
  atlas := chartExtensions_of_smooth contMDiff_id
  embedding := P.leaf_embedding s.property
  smooth := P.leaf_smooth s.property
  extension := chartExtensions_of_smooth (P.leaf_smooth s.property)
  injective := P.leaf_injective s.property
  full := P.levels s

section Framed

variable (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0)
    (first : ∀ p, e p 0 = normal A g t p) (smooth : ∀ i, SmoothField A (fun p => e p i))

/-- With a smooth adapted orthonormal frame the slab is a framed setting. Its leaf fields for the
label map are the normal data, and the frame has an orthonormal pullback to the labels. -/
theorem framed_normal_data (s : J) :
    let C := h.toSetting e orthonormal first smooth
    let L := label_level P s
    C.leafK S (leaf F s) = P.second s ∧
    (∀ i x, mfderiv S A (leaf F s) x (C.leafE S (leaf F s) i x) = e (F (s,x)) i.succ) ∧
    (∀ x i k, NormalLapse.Product.G A g F s x (C.leafE S (leaf F s) i x)
      (C.leafE S (leaf F s) k x) = if i = k then 1 else 0) ∧
    ∀ x i k, P.second s x (C.leafFrame L x i) (C.leafFrame L x k) = C.k i k (F (s,x)) :=
  let C := h.toSetting e orthonormal first smooth
  let L := label_level P s
  ⟨rfl,C.push_leafE L,C.leafE_gram L,C.leafK_entry L⟩

end Framed

end Curvature.Strategy.NormalGraph
