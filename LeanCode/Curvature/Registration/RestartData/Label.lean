import Curvature.Introduction.Development.Controlled
import Curvature.Registration.RestartData.Forms
import Curvature.Introduction.Development.VolumeContinuity.Exterior
import Curvature.Introduction.Development.Datum
import Curvature.DivCurl.LeafRecovery.Low
import Curvature.Geometry.IsometricPullbacks

/-!
# The restart data on the original labels

Step 1 of `st:P0-match:causal:restart`. The labelled embedding of
the full leaf is itself a maximal vacuum hypersurface. Its induced
forms are precisely the pullbacks along the slice diffeomorphism,
which also preserves every intrinsic size.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

universe u

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem label_vacuum (s : J) :
    DivCurl.MaximalVacuum (E := X) g (ambient F s.val)
      (fun x => normal I g t (F (s.val,x))) d.space.slab.orientation := by
  let L := d.maximal_vacuum s
  refine ⟨L.spatial_dim, L.ambient_dim, L.atlas, L.ambient, L.vacuum,
    d.product.leaf_embedding s, d.product.smooth _ s.property, d.product.positive d.space s,
    ?_, fun x => L.unit (d.slice s x), ?_, fun x => L.future (d.slice s x), ?_⟩
  · intro a
    exact (L.normal_smooth a).comp (d.slice s).contMDiff.contMDiffOn (fun _ hx => hx)
  · intro x v
    have hh := L.normal (d.slice s x) (mfderiv S S (d.slice s) x v)
    rwa [d.slice_differential] at hh
  · intro x b hb
    have ht := d.mean_zero s x
    rw [Temporal.Parametrization.mean, Initial.trace_components _ _ b, Initial.inverseGram] at ht
    have he : Matrix.of (fun i j => (d.product.riemannian d.space s).flat x (b i) (b j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hb i j
    rw [he, Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
    simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] using! ht

/-- The carrier and its instances are inherited unchanged from D. -/
def restartData (s : J) : MaximalData.{u} :=
  (d.label_vacuum s).inducedData (d.label_complete s)

theorem restart_metric (s : J) :
    inducedField S S (d.slice s) (inducedField S I (Temporal.inclusion J.toDomain t s) g) = (d.restartData s).g :=
  (d.product.metric_pullback d.space s).symm

theorem restart_second (s : J) :
    inducedField S S (d.slice s) (d.space.spacelike s).k = (d.restartData s).k :=
  (d.product.second_pullback d.space s).symm

theorem restartData_P (s : J) (m : ℕ) :
    (d.restartData s).P m = (d.datum s).P m :=
  IsometricPullback.initial_size (d.restartData s) (d.datum s) (d.slice s)
    (d.restart_metric s) (d.restart_second s) m

end Curvature.Development
