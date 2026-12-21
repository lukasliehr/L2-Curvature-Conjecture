import Curvature.Restart.GraphSlab.Leaves.Size
import Curvature.ClassicalLapse.NormalData
import Curvature.ClassicalLapse.Notation
import Curvature.Introduction.Development.Datum

/-!
# Uniform estimates in the normal labels

Transport sizes by the actual normal parametrization of the
development. This step precedes every use of admissibility.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open Temporal (Leaf Space inclusion Parametrization ProductConclusion)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 650000

open GraphSlab (lengthSup lengthSup_eq)
open ClassicalLapse (tensorSize tensor_size_top)
variable (d : Development D I J g t ι F) (s : J)

theorem label_norm :
    tensorSize (d.product.riemannian d.space s) ⊤
        (Tensor.ofFormField (d.product.second d.space s.val)) =
      lengthSup (d.datum s) := by
  have he := lengthSup_eq (d.labelledDatum s) (d.datum s) (d.slice s)
    (d.product.metric_pullback d.space s).symm (d.product.second_pullback d.space s).symm
  exact (tensor_size_top _ ((d.labelledVacuum s).k_smooth Initial.basis)).trans he

theorem label_size (m : ℕ) : (d.labelledDatum s).P m = (d.datum s).P m :=
  IsometricPullback.initial_size (d.labelledDatum s) (d.datum s) (d.slice s)
    (d.product.metric_pullback d.space s).symm (d.product.second_pullback d.space s).symm m

theorem normal_bounds {H : ℕ → ℝ}
    (h : ∀ t : J, ∀ m : ℕ, lengthSup (d.datum t) + (d.datum t).P m ≤ ENNReal.ofReal (H m)) :
    tensorSize (d.product.riemannian d.space s) ⊤
        (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal (H 0) ∧
      ∀ m : ℕ, (d.labelledDatum s).P m ≤ ENNReal.ofReal (H m) := by
  rw [label_norm d s]
  exact ⟨(le_add_of_nonneg_right zero_le).trans (h s 0),fun m => (label_size d s m).trans_le
    ((le_add_of_nonneg_left zero_le).trans (h s m))⟩

end Curvature.Restart
