import Curvature.Initial.CoreAgreement.Arrays
import Curvature.Initial.ForcedStrip.First
import Curvature.Initial.SelectedCartesian.Smooth

/-!
# Scalar majorants on the open core

Transfer strip integrals with their metric volume to Euclidean
volume only after restricting the integrands. Bounds concern the
original Cartesian representatives and their derivatives.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open scoped ENNReal
open ForcedStrip
open ForcedStrip.Norms (stripLp stripSup magnitude leafLp mixedH leafH)
open SelectedCartesian (inner FirstBounds)
open Continuity (dV length)

variable {C B K : ℝ} {q : ℝ≥0∞}


def densityCost (q : ℝ≥0∞) := (2:ℝ)^(3 / (2*q.toReal))

def volumeCost (q : ℝ≥0∞) := (eLpNorm (fun _ : Ambient => (1:ℝ)) q inner).toReal

theorem density_nonneg (q : ℝ≥0∞) : 0 ≤ densityCost q := by unfold densityCost; positivity
theorem volume_nonneg (q : ℝ≥0∞) : 0 ≤ volumeCost q := ENNReal.toReal_nonneg

local instance : IsFiniteMeasure inner := by
  refine ⟨?_⟩
  rw [SelectedCartesian.inner,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact measure_ball_lt_top

structure Bound (q : ℝ≥0∞) (f : Ambient → ℝ) (C ε : ℝ) : Prop where
  positive : 0 ≤ C
  measurable : AEStronglyMeasurable f inner
  estimate : eLpNorm f q inner ≤ ENNReal.ofReal (C * ε)

namespace Bound

variable {f b : Ambient → ℝ}

theorem strip (H : Datum τ CL ε g k F) (hi : core ⊆ F.S w)
    (hc : 0 ≤ C) (hf : ContinuousOn f (F.S w))
    (h : stripLp F g w q f ≤ ENNReal.ofReal (C*ε)) :
    Bound q f (densityCost q * C) ε := by
  have hm : Inversion.Metric g := ⟨H.ambient.data.metric,H.ambient.data.positive⟩
  have he := (AuxiliaryMetric.compare hm H.ambient.elliptic (core.indicator f) q).1
  rw [eLpNorm_indicator_eq_eLpNorm_restrict core_open.measurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict core_open.measurableSet] at he
  refine ⟨mul_nonneg (density_nonneg q) hc,(hf.mono hi).aestronglyMeasurable core_open.measurableSet,
    he.trans ((mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono hi le_rfl)).trans h)
      _).trans_eq ?_)⟩
  rw [mul_assoc,ENNReal.ofReal_mul (density_nonneg q)]
  rfl

theorem add (h : Bound q f C ε) (k : Bound q b B ε) (hq : 1 ≤ q) (he : 0 ≤ ε) :
    Bound q (fun x => f x + b x) (C+B) ε := by
  refine ⟨add_nonneg h.positive k.positive,h.measurable.add k.measurable,
    (eLpNorm_add_le h.measurable k.measurable hq).trans
      ((add_le_add h.estimate k.estimate).trans_eq ?_)⟩
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg h.positive he) (mul_nonneg k.positive he)]

theorem scale (h : Bound q f C ε) (hc : 0 ≤ K) :
    Bound q (fun x => K * f x) (K*C) ε := by
  refine ⟨mul_nonneg hc h.positive,aestronglyMeasurable_const.mul h.measurable,?_⟩
  change eLpNorm (K • f) q inner ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hc,mul_assoc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right h.estimate _

theorem product (h : Bound 4 f C ε) (h' : Bound 4 b B ε) (he : ε ∈ Ioc (0:ℝ) 1) :
    Bound 2 (fun x => f x * b x) (C*B) ε := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine ⟨mul_nonneg h.positive h'.positive,h.measurable.mul h'.measurable,
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      h'.measurable h.measurable).trans ((mul_le_mul' h.estimate h'.estimate).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (mul_nonneg h.positive he.1.le),mul_mul_mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right he.1.le he.2) (mul_nonneg h.positive h'.positive))

theorem constant (q : ℝ≥0∞) (hc : 0 ≤ C) (he : 0 ≤ ε) :
    Bound q (fun _ => C*ε) (C * volumeCost q) ε := by
  have hi := (memLp_const (μ := inner) (p := q) (1:ℝ)).2.ne
  refine ⟨mul_nonneg hc (volume_nonneg _),aestronglyMeasurable_const,?_⟩
  have hh : (fun _ : Ambient => C*ε) = (C*ε) • (fun _ => (1:ℝ)) :=
    funext fun _ => (mul_one _).symm
  rw [hh,eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg (mul_nonneg hc he),
    mul_right_comm C (volumeCost q) ε,ENNReal.ofReal_mul (mul_nonneg hc he),
    volumeCost,ENNReal.ofReal_toReal hi]

end Bound
end Curvature.Initial.CoreAgreement
