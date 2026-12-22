import Curvature.Initial.HeatRecovery.Source

/-!
# Product norms of the lapse forcing

For `st:fd067-2:heat-q`, convert all geometric terms to the
unweighted graph product. The common incoming constant is used
for the fourth norms of the second form, k and da.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

theorem factor_one (C : ℝ) : 1 ≤ IncomingAll.constant C := IncomingAll.constant_one C

private theorem product_estimate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h v : X → ℝ} {a b c d : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hv : AEStronglyMeasurable v μ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : eLpNorm f 4 μ ≤ ENNReal.ofReal a) (hr : eLpNorm g 2 μ ≤ ENNReal.ofReal b)
    (hk : eLpNorm h 4 μ ≤ ENNReal.ofReal c) (hw : eLpNorm v 4 μ ≤ ENNReal.ofReal d) :
    eLpNorm (fun x => f x ^ 2 + g x + 4*(h x * v x)) 2 μ ≤ ENNReal.ofReal (a^2+b+4*(c*d)) := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have ha : eLpNorm (f*f) 2 μ ≤ ENNReal.ofReal (a^2) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf hf).trans
      ((mul_le_mul' hu hu).trans ?_)
    rw [sq]
    rcases le_total 0 a with ha|ha
    · rw [ENNReal.ofReal_mul ha]
    rw [ENNReal.ofReal_of_nonpos ha,zero_mul]; exact zero_le
  have he : eLpNorm (h*v) 2 μ ≤ ENNReal.ofReal (c*d) := by
    rw [ENNReal.ofReal_mul hc]
    exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hv hh).trans (mul_le_mul' hk hw)
  have he' : eLpNorm ((4:ℝ) • (h*v)) 2 μ ≤ ENNReal.ofReal (4 * (c*d)) := by
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_right he _
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (sq_nonneg a) hb]
  simp only [sq] at ha ⊢
  exact (eLpNorm_add_le ((hf.mul hf).add hg) ((hh.mul hv).const_smul (4:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
      ((eLpNorm_add_le (hf.mul hf) hg (by norm_num)).trans (add_le_add ha hr)) he')

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μ" => volume.restrict (box b)


theorem theta_continuous : ContinuousOn θ (box b) :=
  (PrefixTilt.theta_decay (LapseBridge.chart H) H.prefix).choose_spec.cont

theorem da_continuous : ContinuousOn da (box b) :=
  (PrefixTilt.grad_decay (LapseBridge.chart H) H.prefix
    (NormalLapseEstimate.speed_eq H)).choose_spec.cont

theorem k_continuous : ContinuousOn (tensorLength g' k' ∘ Φ f') (box b) :=
  (NormalLapseEstimate.tensor_continuous (LapseBridge.smoothData H)).comp_continuousOn
    H.measures.smooth_graph.continuousOn

variable (hs : d^2 * ε ≤ 1)
include hs

theorem theta_four : eLpNorm θ 4 μ ≤ ENNReal.ofReal (8 * K * (d^2 * ε)) := by
  have h := PrefixTilt.product_lower (LapseBridge.chart H) H.measures H.prefix
    (by norm_num : (1:ℝ≥0∞) ≤ 4) (PrefixTilt.theta_decay (LapseBridge.chart H) H.prefix)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact h.trans (mul_le_mul_right (IncomingAll.estimates H hs).spatial.theta4 _)

theorem da_four : eLpNorm da 4 μ ≤ ENNReal.ofReal (8 * K * (d * ε)) := by
  have h := PrefixTilt.product_lower (LapseBridge.chart H) H.measures H.prefix
    (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (PrefixTilt.grad_decay (LapseBridge.chart H) H.prefix (NormalLapseEstimate.speed_eq H))
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact h.trans (mul_le_mul_right (IncomingAll.estimates H hs).spatial.da4 _)

theorem k_four :
    eLpNorm (tensorLength g' k' ∘ Φ f') 4 μ ≤ ENNReal.ofReal (8 * K * ε) := by
  have h := (IncomingAll.estimates H hs).spatial.k4
  rw [PrefixTilt.bulk_pull H.prefix (F := tensorLength g' k' ∘ Φ f')
    (V := tensorLength g' k') (fun _ _ => rfl)] at h
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact (FirstOrder.product_lower H.measures
    (NormalLapseEstimate.tensor_continuous (LapseBridge.smoothData H)).continuousOn
    (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (mul_le_mul_right h _)

theorem source_product :
    eLpNorm (StripParabolic.L b g' f' dt' p') 2 μ ≤
      ENNReal.ofReal ((8*K*(d^2*ε))^2 + 8*C*ε + 4*(8*K*ε*(8*K*(d*ε)))) := by
  have he := H.positive
  have hc := zero_lt_one.trans_le H.constant
  have hk := zero_lt_one.trans_le (factor_one C)
  have hd : 0 < d := by linarith [H.size]
  have hm := GraphMeasures.measurable_box b
  refine le_trans (eLpNorm_mono_ae_real ((ae_restrict_mem hm).mono
    (fun _ hw => pointwise H hw))) ?_
  exact product_estimate ((theta_continuous H).aestronglyMeasurable hm)
    ((NormalLapseEstimate.R₀_continuous H.toNormalizedPrefix).aestronglyMeasurable hm)
    ((k_continuous H).aestronglyMeasurable hm) ((da_continuous H).aestronglyMeasurable hm)
    (by positivity) (by positivity) (by positivity) (theta_four H hs)
    (NormalLapseEstimate.R₀_two H.toNormalizedPrefix) (k_four H hs) (da_four H hs)

end Curvature.Initial.HeatRecovery
