import Curvature.Initial.RowProjection.Angular
import Curvature.Initial.RowProjection.Spatial

/-!
# A scalar family on the sphere

Smoothness and the constant exterior keep the actual spatial
representatives. The mixed estimate is recorded on the two angular
frame directions. Test a general unit direction by linearity.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open AngularIncrement (angular)
open RowFields (Scalar)

def slice (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) := u (x,w)

structure Family (P : Pair) (u : Space × Sphere → ℝ) (W : ℝ) : Prop where
  nonneg : 0 ≤ W
  smooth : ContMDiff J 𝓘(ℝ,ℝ) ∞ u
  flat : ∀ w, ∃ a : ℝ, ∀ x, P.G.R₀ < ‖x‖ → u (x,w) = a
  scalar : ∀ w, Scalar P w (slice u w) W
  mixed : ∀ w i, eLpNorm (P.G.gradLength (angular u w (frame w i))) 2 volume ≤
    ENNReal.ofReal (2*P.C₁*W)

variable {P : Pair} {u : Space × Sphere → ℝ} {W : ℝ}

def value (P : Pair) (q : Probe P) (u : Space × Sphere → ℝ) (z : Space × Sphere) :=
  component P q z.2 (slice u z.2) z.1

theorem gradient_two {f : Space → ℝ}
    (h : eLpNorm (P.G.gradLength f) 2 volume ≤ ENNReal.ofReal (2*P.C₁*W)) :
    eLpNorm (classicalGradient f) 2 volume ≤ ENNReal.ofReal (4*P.C₁*W) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := P.G.gradLength f)
    (.of_forall fun x => (gradient_le P x f).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) 2).trans
    ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

namespace Family
variable (h : Family P u W) (q : Probe P) (w : Sphere)
include h

theorem slice_smooth : ContDiff ℝ (∞:ℕ∞ω) (slice u w) :=
  (h.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem smooth_value : ContMDiff J 𝓘(ℝ,ℝ) ∞ (value P q u) :=
  (RowRegular.partial_smooth h.smooth).clm_apply (project_joint P q)

theorem compact : HasCompactSupport (component P q w (slice u w)) := by
  obtain ⟨a,ha⟩ := h.flat w
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) P.G.R₀) fun x hx => ?_
  have hi := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
  have he : slice u w =ᶠ[𝓝 x] fun _ => a :=
    (continuousAt_id.norm.eventually (lt_mem_nhds hi)).mono ha
  rw [component,he.fderiv_eq,fderiv_const_apply,zero_apply]

theorem bound : RowForms.Bound (component P q w (slice u w)) (spatialCost P.C₁ * W) :=
  spatial P q w _ (h.slice_smooth w) (h.scalar w) h.nonneg (h.compact q w)

theorem smooth_mixed (e : planeAt w) : ContDiff ℝ (∞:ℕ∞ω) (angular u w e) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    SelectedCartesian.angular_smooth («J» := fun z y => u (y,z))
      (AngularIncrement.smooth_extend h.smooth x w) e

theorem spatial_angular (e : planeAt w) (he : ‖e‖ = 1) :
    eLpNorm (angular (AngularIncrement.spatial u) w e) 2 volume ≤
      ENNReal.ofReal (8*P.C₁*W) := by
  let G := fun i => angular (AngularIncrement.spatial u) w (frame w i)
  have heq (i) : G i = classicalGradient (angular u w (frame w i)) :=
    funext (AngularIncrement.gradient_angular h.smooth w (frame w i))
  have hc (i) : Continuous (G i) := by
    rw [heq]
    exact (Cap.gradient_smooth (h.smooth_mixed w _)).continuous
  have hn (i) : eLpNorm (G i) 2 volume ≤ ENNReal.ofReal (4 * P.C₁ * W) := by
    rw [heq]
    exact gradient_two (h.mixed w i)
  let A := fun i => (frame w).repr e i • G i
  have hh : angular (AngularIncrement.spatial u) w e = ∑ i, A i := by
    funext x
    let L := RoundCaps.differential (fun z => AngularIncrement.spatial u (x,z)) w
    change L e = _
    rw [← (frame w).sum_repr e,map_sum,Finset.sum_apply]
    simp only [map_smul]
    rfl
  have hu (i) : eLpNorm (A i) 2 volume ≤ ENNReal.ofReal (4 * P.C₁ * W) := by
    rw [show A i = (frame w).repr e i • G i from rfl,eLpNorm_const_smul]
    refine (mul_le_of_le_one_left zero_le ?_).trans (hn i)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr
      ((PiLp.norm_apply_le _ i).trans_eq (((frame w).repr.norm_map e).trans he))
  rw [hh]
  refine (eLpNorm_sum_le (s := Finset.univ)
    (fun i _ => (hc i).aestronglyMeasurable.const_smul ((frame w).repr e i)) (by norm_num)).trans
      ((Finset.sum_le_sum (fun i _ => hu i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Family

end Curvature.Initial.RowProjection
