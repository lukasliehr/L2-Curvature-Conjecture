import Curvature.Introduction.Development.Datum
import Curvature.Introduction.Development.VolumeContinuity.Exterior

/-!
# Maximal vacuum data on the original labels

For `st:fe198-1:normal-data`, use the original label manifold at
every time. In particular the momentum constraint is expressed
with the Levi-Civita connection of the pulled back metric.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf ambient)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

/-- The lapse as a function of the real clock and the initial label. -/
def labelLapse (_d : Development D I J g t ι F) (s : ℝ) := lapse I g t ∘ ambient F s

theorem labelledVacuum (s : J) :
    DivCurl.MaximalVacuum (E := X) g (ambient F s.val)
      (fun x => normal I g t (F (s.val,x))) d.space.slab.orientation := by
  let L := d.product.spacelike d.space s
  refine ⟨L.spatial_dim,L.ambient_dim,L.atlas,L.ambient,d.vacuum,L.embedding,L.smooth,
    L.positive,L.normal_smooth,L.unit,L.normal,L.future,?_⟩
  intro p b hb
  have ht := d.mean_zero s p
  rw [Temporal.Parametrization.mean,Initial.trace_components _ _ b,Initial.inverseGram] at ht
  have he : Matrix.of (fun i j => (d.product.riemannian d.space s).flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [he,Matrix.inv_eq_left_inv (Matrix.one_mul _)] at ht
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    using! ht

theorem labelConstraints (s : J) :
    Initial.Constraints (d.product.riemannian d.space s) (d.product.second d.space s.val) :=
  fun p => ⟨d.mean_zero s p,(d.labelledVacuum s).initial_divergence p,
    (d.labelledVacuum s).scalar_eq_kLength_sq p⟩

def labelledDatum (s : J) : MaximalData.{u} where
  M := D.M
  g := d.product.metric s.val
  metric := d.product.riemannian d.space s
  complete := d.label_complete s
  k := d.product.second d.space s.val
  regular := (Tensor.regularOn_ofFormField_iff _).mp ((d.labelledVacuum s).k_smooth Initial.basis)
  symmetric := (d.labelledVacuum s).second_symmetric
  constraints := d.labelConstraints s

theorem normal_data (hd : d.Smooth) :
    Temporal.ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ ι F ∧
    EqOn F (fun z => d.space.trajectory hd d.cauchy (ι z.2) z.1) (J.carrier ×ˢ univ) ∧
    (∀ p : M, d.product.homeo.symm p = (d.space.time p,d.product.label p)) ∧
    (∀ s : J, (d.labelledDatum s).g = inducedField S S (d.product.map s)
      (inducedField S I (Temporal.inclusion J.toDomain t s) g) ∧
      (d.labelledDatum s).k = inducedField S S (d.product.map s) (d.space.spacelike s).k ∧
      (∀ y : Leaf J.toDomain t s, (d.slice s).symm y = d.product.label y.val) ∧
      (∀ x, d.product.mean d.space s x = 0)) :=
  ⟨d.smooth_product hd,d.trajectory_eq hd,
    fun p => Prod.ext (Subtype.ext (d.product.fst_inverse p)) rfl,
    fun s => ⟨d.product.metric_pullback d.space s,d.product.second_pullback d.space s,
      d.product.diffeo_symm_apply d.space s,d.mean_zero s⟩⟩

end Curvature.Development
