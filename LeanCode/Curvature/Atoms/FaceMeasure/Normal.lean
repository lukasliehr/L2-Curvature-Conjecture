import Curvature.Bel.Boundary.Measure
import Curvature.Geometry.EmbeddedClock
import Curvature.Measure.Coarea.Temporal.Basic

/-!
# The clock-normalized generator of a null face

Part 16, Lemma 105.1 (`st:fb156-1:face-measure`). Nullity is expressed
by degeneracy of the actual restricted form. The face may be empty and
its immersion may meet the ambient boundary. The clock and metric can
also be those of a larger slab containing the indicated time strip.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Bel.Boundary

local notation "A" => 𝓡∂ 3
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]

/-- The embedding and its cap condition, with the ambient clock data
needed on the face. The smooth extension is the half-chart convention
(C1) of Definition 30.6. -/
structure NullFace (J : ModelWithCorners ℝ F K) (g : BilinearField J N)
    (t : N → ℝ) (a b : ℝ) (j : M → N) : Prop where
  dim : finrank ℝ F = 4
  metric : IsLorentzian J g
  clock : SmoothScalar J t
  timelike : ∀ q, clockSquare J g t q < 0
  lt : a < b
  values : ∀ p, t (j p) ∈ Icc a b
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff A J ∞ j
  extensions : HasChartExtensions A J j
  immersion : ∀ p, Function.Injective (mfderiv A J j p)
  null : ∀ p, ∃ u : TangentSpace A p, u ≠ 0 ∧
    ∀ v, g (j p) (mfderiv A J j p u) (mfderiv A J j p v) = 0
  boundary : ∀ p, (A).IsBoundaryPoint p → t (j p) = a ∨ t (j p) = b

namespace NullFace

variable {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)

include h

theorem smooth_time : ContMDiff A R ∞ (t ∘ j) := by
  suffices ht : ContMDiff J R ∞ t from ht.comp h.smooth
  intro p
  have hp := mem_extChartAt_source (I := J) p
  obtain ⟨τ, D, hτ⟩ := h.clock p p hp
  have hc := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).contMDiffAt
  apply (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with z hz hD
  exact (hτ.agrees _ hz hD).symm

theorem exists_generator (p : M) :
    ∃ L : TangentSpace J (j p),
      L ∈ LinearMap.range (mfderiv A J j p).toLinearMap ∧
      g (j p) L (normal J g t (j p)) = -1 ∧
      ∀ v, g (j p) L (mfderiv A J j p v) = 0 := by
  obtain ⟨u, hu, hn⟩ := h.null p
  let W := mfderiv A J j p u
  let T := normal J g t (j p)
  have hw : W ≠ 0 := (map_ne_zero_iff _ (h.immersion p)).mpr hu
  have hp : g (j p) W T ≠ 0 := by
    intro he
    have H := h.metric.observer_positive (normal_unit (h.timelike (j p))) hw
    rw [Observer.form_apply] at H
    change 0 < g (j p) W W + 2 * g (j p) W T * g (j p) W T at H
    rw [he, show g (j p) W W = 0 from hn u, mul_zero, zero_add] at H
    exact lt_irrefl _ H
  refine ⟨-(g (j p) W T)⁻¹ • W, ⟨-(g (j p) W T)⁻¹ • u, map_smul _ _ _⟩, ?_, ?_⟩
  · change g (j p) _ T = -1
    rw [map_smul (g (j p)), smul_apply, smul_eq_mul, neg_mul, inv_mul_cancel₀ hp]
  · intro v
    rw [map_smul (g (j p)), smul_apply, show g (j p) W _ = 0 from hn v, smul_zero]

/-- The null generator, normalized by the clock normal at every point. -/
def L : Along J j := fun p => (h.exists_generator p).choose

theorem tangent (p : M) : h.L p ∈ LinearMap.range (mfderiv A J j p).toLinearMap :=
  (h.exists_generator p).choose_spec.1

theorem pairing (p : M) : g (j p) (h.L p) (normal J g t (j p)) = -1 :=
  (h.exists_generator p).choose_spec.2.1

theorem orthogonal (p : M) (v : TangentSpace A p) :
    g (j p) (h.L p) (mfderiv A J j p v) = 0 :=
  (h.exists_generator p).choose_spec.2.2 v

theorem nullVector (p : M) : NullVector g (h.L p) := by
  constructor
  · intro hz
    have he := h.pairing p
    simp [hz] at he
  · obtain ⟨v, hv⟩ := h.tangent p
    exact (congrArg (g (j p) (h.L p)) hv.symm).trans (h.orthogonal p v)

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

theorem tangent_eq_ker (p : M) :
    LinearMap.range (mfderiv A J j p).toLinearMap =
      LinearMap.ker (h.metric.toSmoothMetric.flat (j p) (h.L p)) := by
  let D := h.metric.toSmoothMetric.flat (j p) (h.L p)
  letI := tangent_finite J (j p)
  letI := tangent_finite A p
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    exact h.orthogonal p v
  · have hs : Function.Surjective D := by
      intro r
      refine ⟨-r • normal J g t (j p), ?_⟩
      rw [map_smul, smul_eq_mul, show D _ = -1 from h.pairing p, mul_neg_one, neg_neg]
    have hn := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, tangent_finrank, h.dim] at hn
    rw [LinearMap.finrank_range_of_inj (h.immersion p), tangent_finrank]
    change finrank ℝ (LinearMap.ker D) ≤ finrank ℝ E
    simpa [E] using (show finrank ℝ (LinearMap.ker D) ≤ 3 by omega)

theorem unique (p : M) (W : TangentSpace J (j p))
    (hn : ∀ v, g (j p) W (mfderiv A J j p v) = 0)
    (he : g (j p) W (normal J g t (j p)) = -1) : W = h.L p := by
  apply h.metric.nondegenerate
  ext u
  let T := normal J g t (j p)
  let r := g (j p) (h.L p) u
  have hu : u + r • T ∈ LinearMap.range (mfderiv A J j p).toLinearMap := by
    rw [h.tangent_eq_ker]
    change g (j p) (h.L p) (u + r • T) = 0
    rw [map_add, map_smul, smul_eq_mul, show g (j p) (h.L p) T = -1 from h.pairing p]
    rw [mul_neg_one]; exact add_neg_cancel r
  obtain ⟨v, hv⟩ := hu
  have hz : g (j p) W (u + r • T) = 0 := (congrArg _ hv.symm).trans (hn v)
  rw [map_add, map_smul, smul_eq_mul, show g (j p) W T = -1 from he, mul_neg_one,
    ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem dt (p : M) :
    mvfderiv J t (j p) (h.L p) = (lapse J g t (j p))⁻¹ := by
  have e := (h.metric.symm (j p) _ _).trans (h.pairing p)
  rw [normal, map_smul (g _), smul_apply, smul_eq_mul,
    h.metric.toSmoothMetric.gradient_pairing, neg_mul, neg_inj] at e
  exact eq_inv_of_mul_eq_one_right e

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem future (p : M) : 0 < mvfderiv J t (j p) (h.L p) := by
  rw [h.dt]
  exact inv_pos.mpr (lapse_pos (h.timelike _))

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem time_surjective (p : M) : Function.Surjective (mvfderiv A (t ∘ j) p) := by
  obtain ⟨u, hu⟩ := h.tangent p
  have he : mvfderiv A (t ∘ j) p u = (lapse J g t (j p))⁻¹ := by
    have hc := mfderiv_comp p (h.clock.mdifferentiable (j p)) (h.smooth.mdifferentiable (by simp) p)
    have hv : mfderiv A J j p u = h.L p := hu
    exact (DFunLike.congr_fun hc u).trans ((congrArg (mvfderiv J t (j p)) hv).trans (h.dt p))
  intro r
  exact ⟨(r * lapse J g t (j p)) • u, by
    rw [map_smul, he, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ (lapse_pos (h.timelike _)).ne', mul_one]⟩

end NullFace
end Curvature.Atoms
