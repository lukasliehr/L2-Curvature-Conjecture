import Curvature.Introduction.Development.Observer
import Curvature.Connection.Setting.Scalar
import Curvature.Geometry.EmbeddedClock

/-!
# The clock normal as an ambient extension

Lemma 1.13 (st:ff001-1:normal). The smoothness assertions are
made with the entire extended chart at each time face. The causal
test includes nonzero null vectors and the derivative is taken with
the actual ambient connection on the original leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

namespace Temporal.Space
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

include h

section
omit [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem clock_normal (ht : SmoothScalar I t) :
    SmoothField I (gradient I g t) ∧ SmoothScalar I (lapse I g t) ∧
      SmoothField I (normal I g t) :=
  ⟨Coarea.smooth_gradient h.slab.metric.toSmoothMetric ht,
    h.slab.metric.smooth_lapse ht h.slab.timelike,
    h.slab.metric.smooth_normal ht h.slab.timelike⟩

theorem clock_orientation (p : M) :
    Timelike g (gradient I g t p) ∧ h.slab.orientation.future p (-gradient I g t p) ∧
      h.slab.orientation.future p (normal I g t p) ∧
      g p (normal I g t p) (normal I g t p) = -1 ∧ 0 < lapse I g t p :=
  ⟨h.slab.timelike p,h.slab.negative_gradient_future p,h.slab.normal_future p,h.slab.unit p,
    h.slab.lapse_pos p⟩

omit [IsManifold I ∞ M] in
theorem future_causal (p : M) (v : TangentSpace I p) :
    Causal.Future I g (normal I g t) p v ↔
      v ≠ 0 ∧ g p v v ≤ 0 ∧ g p (-gradient I g t p) v < 0 := by
  have he : g p (normal I g t p) v = lapse I g t p * g p (-gradient I g t p) v := by
    rw [normal,neg_smul,← smul_neg,map_smul,smul_apply,smul_eq_mul]
  have H : lapse I g t p * g p (-gradient I g t p) v < 0 ↔ g p (-gradient I g t p) v < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (h.slab.lapse_pos p)
      (b := g p (-gradient I g t p) v) (c := 0))
  exact ⟨fun h => ⟨h.nonzero,h.causal,H.mp (he.symm.trans_lt h.directed)⟩,
    fun h => ⟨h.1,h.2.1,he.trans_lt (H.mpr h.2.2)⟩⟩

end

theorem ambient_second (ht : SmoothScalar I t) (s : J)
    (p : Leaf J t s) (u v : TangentSpace S p) :
    g p.val (normal I g t p.val) (mfderiv S I (inclusion J t s) p u) = 0 ∧
      (h.spacelike s).k p u v =
        -g p.val (h.slab.metric.vectorDerivative (normal I g t) p.val
          (mfderiv S I (inclusion J t s) p u)) (mfderiv S I (inclusion J t s) p v) := by
  refine ⟨h.slab.metric.normal_orthogonal (h.slab.dt_slice s p u),?_⟩
  rw [(h.spacelike s).k_apply]
  have he := h.slab.metric.toSmoothMetric.derivativeAlong_restrict
    ((h.slab.smooth s).mdifferentiable (by simp) p) (h.clock_normal ht).2.2 u
  exact congrArg (fun w => -g p.val w (mfderiv S I (inclusion J t s) p v)) he

end Temporal.Space
end Curvature
