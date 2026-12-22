import Curvature.Initial.SpatialImprovement.Defect
import Curvature.Initial.SpatialImprovement.Estimates

/-!
# The spatial witness from the common heat estimate

Proposition `st:PI-regx:forced-strip:improve`. The output is a single
witness for the fixed cutoff preparation and prefix constant. The joined
metric and second fundamental form used for the pointwise forcing are
the ones supplying the incoming graph.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open Extension.Classical (Choices Setup)
open Annulus (Parameters CutoffInput)


theorem witness {c : Choices} {S : Setup c} (p : Parameters S) (C₀ : ℝ) (hC : 1 ≤ C₀)
    {CD : ℝ} (hCD : 1 ≤ CD)
    (ha : ∀ D : CutoffInput p, ∀ x, Annulus.defectLength D.g D.k x ≤ CD * D.d.η.toReal)
    (hheat : ∀ {ε b d : ℝ} {g k : Field} {Q : Mat 3} {s : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) s}
      (H : TrialPrefix C₀ ε g k Q u b d),
      NormalLapseEstimate.Defect b ε (rotate Q g) (rotate Q k) u.solution.f CD →
      d^2 * ε ≤ HeatRecovery.threshold C₀ CD →
      HeatRecovery.total b H.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤
        ENNReal.ofReal (HeatRecovery.constant C₀ CD * NormalLapseEstimate.L d ε)) :
    ∃ D₀ CL CG εL : ℝ, Improvement.Witness p C₀ D₀ CL CG εL := by
  let d := 32 * constant C₀ CD
  let τ := threshold C₀ CD
  let CL := d^3
  let CG := PrefixGeometry.constant C₀ CL
  have hd : 2 ≤ d := by
    unfold d
    linarith only [constant_one C₀ CD]
  have hd' := one_le_two.trans hd
  have hl : 1 ≤ CL := one_le_pow₀ hd'
  have hg : 1 ≤ CG := PrefixGeometry.constant_one C₀ hl
  refine ⟨d,CL,CG,smallness d τ CL CG,hC,hd,le_rfl,hg,
    smallness_mem hd' (threshold_pos C₀ hCD) hl hg,geometric_small _ _ _ hg,
    local_small _ _ _ hl,?_⟩
  intro D hD Q s u b hp hu hv
  obtain ⟨he,hs⟩ := input_small hd' hD
  have h : Rates (constant C₀ CD) d D.d.η.toReal :=
    ⟨constant_one ..,rfl,hp.prepared.positive_size,he⟩
  have H : TrialPrefix C₀ D.d.η.toReal D.g D.k Q u b d := ⟨hp,hd,hu,hv⟩
  have hF := defect hp.chart.orthogonal D (ha D) b u.solution.f
  exact from_heat H h hs (hheat H hF (le_min_iff.mp (le_min_iff.mp hs).2).2)

end Curvature.Initial.SpatialImprovement
