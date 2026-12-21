import Curvature.Initial.Structure.Gauss
import Curvature.Initial.Structure.Normal
import Curvature.Initial.Structure.Surface.Ricci

/-!
# The two tangential Riccati identities

For `st:initial-angular:structure` (c), the signed Ricci formula
is used with positive normal sign. Its electric term has the
normal in the first and third slots. The remaining second-form
product is the metric pairing of the two shape vectors.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (s : ℝ) (x : level U u s)

local notation "J" => 𝓘(ℝ,Plane)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem leaf_ricci :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v w : TangentSpace J x,
      (D.riemannian s).toSmoothMetric.ricciValue x v w =
        D.gaussCurvature s x * D.gamma s x v w := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨e,he⟩ := D.exists_frame s x
  exact (D.riemannian s).ricci_two e he

theorem shape_contraction :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v w : TangentSpace J x,
      (D.hypersurface s).form x v ((D.hypersurface s).shape x w) =
        D.thetaSq x.val (D.incl s x v) (D.incl s x w) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v w
  rw [← (D.hypersurface s).shape_lower,D.thetaSq_apply,D.shape_incl,D.shape_incl]
  rfl

theorem surface_ricci :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
      D.gaussCurvature s x * D.gamma s x v w =
        D.metric.ricciValue x.val (D.incl s x v) (D.incl s x w) -
        D.metric.four x.val (normal g u x.val) (D.incl s x v) (normal g u x.val) (D.incl s x w) +
        D.mean x.val * D.theta x.val (D.incl s x v) (D.incl s x w) -
        D.thetaSq x.val (D.incl s x v) (D.incl s x w) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v w
  have he := (D.hypersurface s).ricci_formula x v w
  rw [one_mul,one_mul,D.shape_contraction s x v w,D.form_eq,D.restrict_apply,← D.mean_eq s x] at he
  rw [← D.leaf_ricci s x v w,add_sub_assoc]
  exact he

theorem riccati_iff :
    letI := (D.embedded s).charted
    ∀ (v w : TangentSpace J x) (A B : ℝ),
      0 = A + B + D.thetaSq x.val (D.incl s x v) (D.incl s x w) +
        D.metric.four x.val (normal g u x.val) (D.incl s x v) (normal g u x.val) (D.incl s x w) ↔
      A + B + D.mean x.val * D.theta x.val (D.incl s x v) (D.incl s x w) -
        D.gaussCurvature s x * D.gamma s x v w =
          -D.metric.ricciValue x.val (D.incl s x v) (D.incl s x w) := by
  letI := (D.embedded s).charted
  intro v w A B
  rw [D.surface_ricci s x v w]
  constructor <;> intro he <;> linarith only [he]

end Curvature.Initial.LocalLevels.Data
