import Curvature.Initial.SelectedPerturbation.Outer
import Curvature.Initial.SelectedPerturbation.Metric

/-!
# Selection of the common perturbation threshold

All choices precede the cutoff input, the horizontal frame and
the branch sign. The normalized-data comparison uses precisely
the annular witnesses of the selected strip.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
open Inversion (η δ)
open Sobolev (S₃ S₃_pos)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Extension.Classical (Setup)

variable {c : Extension.Classical.Choices} {A : Setup c} {p₀ : Parameters A}

variable (P : SelectedParameters p₀) (W : SelectedSeed.Selection P) (C' : ℝ)

def buffer : CartesianBuffer.Constants W.strip :=
  (CartesianBuffer.constants W.strip).some

def coefficient :=
  max 1 (max C' (sumCost ((buffer P W).C' P.spatial)))

theorem coefficient_one : 1 ≤ coefficient P W C' := le_max_left ..

theorem scalar_le : C' ≤ coefficient P W C' := (le_max_left ..).trans (le_max_right ..)

theorem outer_le : sumCost ((buffer P W).C' P.spatial) ≤ coefficient P W C' :=
  (le_max_right ..).trans (le_max_right ..)

def transferCost := (PhysicalVelocity.estimate _ (coefficient_one P W C')).choose

theorem transfer_one : 1 ≤ transferCost P W C' :=
  (PhysicalVelocity.estimate _ (coefficient_one P W C')).choose_spec.1

def metricCost := PhysicalTransfer.constant W.strip.Cdata (W.strip.T 2)

theorem metric_one : 1 ≤ metricCost P W :=
  PhysicalTransfer.constant_one W.strip.one (W.strip.positive 2 le_rfl)

def threshold :=
  min (SelectedSeed.threshold P W) (min (buffer P W).δ
    (min (4*(buffer P W).common P.spatial)⁻¹ (limit (transferCost P W C') (metricCost P W))))

theorem threshold_le : threshold P W C' ≤ SelectedSeed.threshold P W :=
  min_le_left ..

theorem threshold_mem : threshold P W C' ∈ Ioc (0:ℝ) 1 := by
  have hc := (buffer P W).one_le P.spatial
  exact ⟨lt_min (SelectedSeed.range P W).1 (lt_min (buffer P W).small.1
    (lt_min (by positivity) (limit_pos (transfer_one P W C') (metric_one P W)))),
    (threshold_le P W C').trans ((SelectedSeed.range P W).2.trans p₀.eta_range.2.2)⟩

theorem scales (hε : ε ≤ threshold P W C') :
    ε ≤ SelectedSeed.threshold P W ∧ ε ≤ (buffer P W).δ ∧
    (buffer P W).common P.spatial * ε ≤ 1/4 ∧
    ε ≤ limit (transferCost P W C') (metricCost P W) := by
  obtain ⟨hs,hb,hc,hl⟩ := (show ε ≤ SelectedSeed.threshold P W ∧ ε ≤ (buffer P W).δ ∧
      ε ≤ (4*(buffer P W).common P.spatial)⁻¹ ∧
      ε ≤ limit (transferCost P W C') (metricCost P W) by
    simpa only [threshold,le_min_iff] using hε)
  have ho := (buffer P W).one_le P.spatial
  rw [← one_div,le_div_iff₀' (by positivity)] at hc
  exact ⟨hs,hb,by linarith only [hc],hl⟩

theorem normalized (D : CutoffInput p₀) :
    δ D.h D.g ≤ ENNReal.ofReal (metricCost P W * D.d.η.toReal) := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (metric_one P W)),
    ENNReal.ofReal_toReal D.d.finite.ne]
  exact PhysicalTransfer.normalized_bound D W.strip.one (W.strip.positive 2 le_rfl)
    (W.strip.normalized D)

end Curvature.Initial.SelectedPerturbation
