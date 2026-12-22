import Curvature.Optical.SectionCurl.Commutator.Rotation.Basic
import Curvature.Optical.SectionCurl.Commutator.Spatial
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Comparing the metric equations with their geometric source

For `st:hodge:codazzi` on a transported chart, identify the time
form of the commutator with the actual lapse-weighted null form.
The spatial differentiation of this identification takes place on
the entire fixed-time plane, including a plane at either cap.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (Basis₂)
open ClosedData
open SectionCurl (spatial)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d univ x u) {t : ℝ} {z : ℝ × X}

local notation "J" => Time.Domain.closedInterval d.lt

theorem commutator_metric : SectionCurl.Commutator.Metric J P.γ :=
  ⟨fun _ hz => (P.smooth_γ ⟨hz,mem_univ _⟩).regular hz,fun _ ht => P.cutMetric ht⟩

theorem K_eq (hz : z ∈ ClosedData.cylinder a c X) :
    SectionCurl.Commutator.K J P.γ z = P.n z • P.second z := by
  ext v w
  have hh := SectionCurl.Commutator.D_time
    ((P.commutator_metric.smooth.clm_apply (contDiffOn_const (c := v))).clm_apply
      (contDiffOn_const (c := w))) (z := z) hz
  have hi := (J).uniqueDiff _ hz.1
  have he := (hh.derivWithin hi).symm.trans
    ((P.metric_derivative (z := z) ⟨hz,mem_univ _⟩ v w).derivWithin hi)
  rw [SectionCurl.Commutator.D_eval₂ _ hz P.commutator_metric.smooth,P.K_apply] at he
  rw [SectionCurl.Commutator.K,smul_apply,smul_apply,smul_eq_mul,he,
    smul_apply,smul_apply,smul_eq_mul]
  ring

theorem A_eq (hz : z ∈ ClosedData.cylinder a c X) :
    SectionCurl.Commutator.A J P.γ z = P.A z := by
  rw [SectionCurl.Commutator.A,P.K_eq hz]
  rfl

theorem slice_K (ht : t ∈ Icc a c) :
    SectionCurl.Commutator.slice (SectionCurl.Commutator.tensor
      (SectionCurl.Commutator.K J P.γ)) t = fun y => P.K (t,y) := by
  funext y
  symm
  apply SectionCurl.Commutator.tensor_eq (F := P.K) (z := (t,y))
  intro v w
  rw [P.K_eq (z := (t,y)) (ClosedData.mem ht),P.K_apply]
  rfl

theorem nablaK_eq (ht : t ∈ Icc a c) (y b v w : X) :
    SectionCurl.Commutator.nablaK J P.γ (t,y) b v w =
      bilinear (spatial (P.cutMetric ht) (fun q => P.K (t,q)) y b) v w := by
  have hh := P.commutator_metric.spatial_K (z := (t,y)) (ClosedData.mem ht) b v w
  rw [P.slice_K ht] at hh
  exact hh.symm

end Curvature.Optical.Transported
