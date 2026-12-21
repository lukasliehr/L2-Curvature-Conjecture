import Curvature.Cartan.Slab.Frame
import Curvature.Cartan.Slab.Measure
import Curvature.Cartan.Slab.Potential
import Curvature.Cartan.Slab.Product
import Curvature.Geometry.NormalLapse.Traces

/-!
# Geometry of the reference slab

Definition 122.7 (`st:cartan-wave:slab`). The spatial trace vanishes
on both the actual embedded leaf and the full pullback to the initial
labels. Hence later uses of the normal product and of the frame refer
to the same maximality condition.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

namespace ReferenceSlab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} (h : ReferenceSlab C J a b Φ)

theorem trace_zero {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] {j : N → M} {s : ℝ} (L : Connection.Level I S t s j) (p : N) :
    Initial.trace (C.spatial L) (C.leafK S j) p = 0 := by
  let e := C.leafFrame L p
  have he : (Matrix.of fun i k => (C.spatial L).flat p (e i) (e k)) = 1 := by
    ext i k
    rw [Matrix.one_apply]
    exact C.leafFrame_orthonormal L p i k
  rw [Initial.trace_components _ _ e, Initial.inverseGram, he, Matrix.inv_eq_left_inv
    (Matrix.one_mul _)]
  simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] using! C.leafK_trace L p

theorem maximal (s : J) (p : Leaf J t s) :
    Initial.trace (h.slab.slice_metric s) (C.leafK S (inclusion J t s)) p = 0 :=
  trace_zero (C := C) (h.level s) p

theorem product_maximal : h.product.Maximal := by
  intro s x
  have hs := h.product.slab
  have L : Connection.Level I S t s.val (NormalLapse.leaf Φ s.val) :=
    ⟨chartExtensions_of_smooth contMDiff_id, hs.embedding s, hs.smooth s,
      chartExtensions_of_smooth (hs.smooth s), hs.immersion s, hs.levels s⟩
  exact trace_zero (C := C) L x

theorem observer_square (C : Setting I g t) (p : M) {r s : ℕ}
    (T : Tensor (TangentSpace I p) r s) :
    C.metric.observerNorm (normal_unit (C.timelike p)) T ^ 2 =
      ∑ i, (Tensor.components (C.frame p) r s T i)^2 := by
  have ho : Observer.OrthoFrame (Observer.form (g p).toBilinForm (normal I g t p))
      (C.frame p) := by
    rw [← C.first]
    exact (C.orthonormal p).ortho
  have he (i j) : C.metric.observerFlat (normal_unit (C.timelike p))
      (C.frame p i) (C.frame p j) = if i = j then 1 else 0 := ho i j
  rw [IsLorentzian.observerNorm,Tensor.metricNorm_ortho he,EuclideanSpace.real_norm_sq_eq]

end ReferenceSlab
end Curvature.Cartan
