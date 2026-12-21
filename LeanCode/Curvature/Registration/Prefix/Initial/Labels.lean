import Curvature.Registration.Prefix.Physical
import Curvature.Registration.Global.InitialVolume
import Curvature.Geometry.MaximalSlab.Intrinsic
import Curvature.DivCurl.LeafRecovery.Low

/-!
# The rescaled initial labels and ambient sizes

Lemma 130.6 (`st:fd195-1:initial`). The original cap map is an
isometry after scaling both induced metrics. Its volume identity
therefore transports every restricted ambient tensor length while
leaving all its slots ambient. The lower volume radius uses only
the original bound on the initial leaf and the range of the scale.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.PhysicalPrefix
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {K v₀ T₀ η r : ℝ} {m j u v : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)
attribute [local instance] Temporal.Space.leaf_countable

theorem initial_radius : ENNReal.ofReal v₀ ≤ volumeRadius P.W.D.metric 1 := by
  rw [← P.W.dev.initial_radius]
  exact (P.W.window.curvature.bound P.start (P.mem _)).2

private theorem scale_geometry {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {g h : BilinearField S N} (hg : IsRiemannian S g) (hh : IsRiemannian S h)
    (hr : 0 < r) (he : h = (r^2)⁻¹ • g) (hc : hg.LengthComplete) :
    hh.LengthComplete ∧ volumeRadius hh 1 = volumeRadius hg r := by
  subst h
  exact ⟨MaximalSlab.complete_scale hg hr hh hc,
    (MaximalSlab.radius_scale hg hr hh 1).trans (by rw [mul_one])⟩

theorem scaled_complete : P.scaled_initial.spatial.LengthComplete :=
  (scale_geometry P.W.D.metric P.scaled_initial.spatial P.scale_pos
    P.scaled_forms.1 P.W.D.complete).1

theorem scaled_radius :
    ENNReal.ofReal v₀ ≤ volumeRadius P.scaled_initial.spatial 1 := by
  have he := (scale_geometry P.W.D.metric P.scaled_initial.spatial P.scale_pos
    P.scaled_forms.1 P.W.D.complete).2
  rw [he]
  exact P.initial_radius.trans (volumeRadius.antitone _ P.scale_le)

/-- The scaled datum uses the actual initial embedding, without
introducing a new manifold or a different coordinate realization. -/
def scaled_datum := P.scaled_initial.inducedData P.scaled_complete

theorem scaled_size (j : ℕ) : P.scaled_datum.P j = P.Qₑ j :=
  rfl

theorem initial_metric :
    inducedField S S (P.W.dev.slice P.start)
        (inducedField S P.W.I (inclusion P.W.J.toDomain P.W.t P.start) ((r^2)⁻¹ • P.W.g)) =
      inducedField S P.W.I P.ι ((r^2)⁻¹ • P.W.g) := by
  funext x
  ext u v
  rw [inducedField_apply,inducedField_apply,inducedField_apply,
    P.W.dev.slice_differential,P.W.dev.slice_differential]
  rfl

theorem initial_volume :
    (volumeMeasure P.scaled_initial.spatial).map (P.W.dev.slice P.start) =
      volumeMeasure (P.leaf P.start).spatial :=
  IsometricPullback.volume_pushforward (P.W.dev.slice P.start) P.scaled_initial.spatial
    (P.leaf P.start).spatial P.initial_metric b₀

theorem initial_WSize (i : ℕ) :
    P.scaled_initial.WSize b₀ i 2 =
      eLpNorm ((P.leaf P.start).WLength i) 2 (volumeMeasure (P.leaf P.start).spatial) := by
  have hm : MeasurableEmbedding (P.W.dev.slice P.start) :=
    (P.W.dev.slice P.start).toHomeomorph.measurableEmbedding
  rw [← P.initial_volume,hm.eLpNorm_map_measure,DivCurl.MaximalVacuum.WSize,
    IsRiemannian.scalarLp_univ]
  exact eLpNorm_completion_eq (μ := volumeMeasure P.scaled_initial.spatial)
    (P.scaled_initial.continuous_WLength i).aestronglyMeasurable 2

theorem initial_hₑ (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), P.scaled_initial.WSize b₀ i 2) = P.hₑ j P.start :=
  Finset.sum_congr rfl fun i _ => P.initial_WSize i

theorem low_size :
    P.scaled_initial.spatial.intrinsicSize (P.scaled_initial.k_smooth Initial.basis).coarea 0 ≤
      ENNReal.ofReal 1 :=
  (P.ofReal_Q (Nat.zero_le m)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (P.Q_zero.trans P.size.2))

end Curvature.Registration.PhysicalPrefix
