import Curvature.Initial.SelectedStrip.Lower
import Curvature.Initial.Continuity.Phase

/-!
# Graph coordinates and area norms through the two caps

These conventions apply to an arbitrary smooth increasing graph
on the closed interval. No slope or lapse bound is used here.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedStrip
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

open Parabolic.Graph (horizontal vertical point q lift lift_apply lift_sum weight W)
open Continuity (Prefix rho area cartesian direction box_mono box_unique region)

variable {f dt : Label → ℝ} {g : Field} {z : Label} (h : Prefix 2 f dt)

def timeVector (dt : Label → ℝ) (z : Label) := point 0 (dt z)
def velocity (g : Field) (f dt : Label → ℝ) (z : Label) :=
  timeVector dt z - Continuity.a g f dt z • Parabolic.Graph.normal g f z

def drift (g : Field) (f dt : Label → ℝ) (z : Label) :=
  -(Continuity.a g f dt z) • horizontal (Parabolic.Graph.normal g f z)

theorem velocity_horizontal (g : Field) (f dt : Label → ℝ) (z : Label) :
    horizontal (velocity g f dt z) = drift g f dt z := by
  rw [velocity,timeVector,map_sub,Parabolic.Graph.horizontal_point,map_smul,zero_sub,drift,neg_smul]

theorem tangent (hg : ∀ x, (g x).PosDef) (f dt : Label → ℝ) (z : Label) :
    ⟪q (slope f z),velocity g f dt z⟫ = 0 := by
  have he := Parabolic.Graph.form_N_self (hg (Φ f z)) (slope f z)
  rw [Parabolic.Graph.form_N (hg _),← div_eq_inv_mul,
    div_eq_iff (Parabolic.Graph.W_pos (hg _) _).ne',one_mul] at he
  rw [velocity,inner_sub_right,real_inner_smul_right,timeVector,
    Parabolic.Graph.q_pair,Parabolic.Graph.horizontal_point,Parabolic.Graph.vertical_point,
    inner_zero_right,sub_zero,Parabolic.Graph.normal,he,Continuity.a,weight,
    div_mul_cancel₀ _ (Parabolic.Graph.W_pos (hg _) _).ne',sub_self]

theorem velocity_eq (hg : ∀ x, (g x).PosDef) (f dt : Label → ℝ) (z : Label) :
    velocity g f dt z = ∑ i, drift g f dt z i • Parabolic.Graph.X (slope f z) i := by
  have hh := tangent hg f dt z
  rw [Parabolic.Graph.q_pair,sub_eq_zero] at hh
  rw [← velocity_horizontal,lift_sum,lift_apply,← hh,Parabolic.Graph.point_split]

include h

theorem derivative_time (hz : z ∈ box 2) :
    HasDerivWithinAt (fun t => Φ f (t,z.2)) (timeVector dt z) (times 2) z.1 :=
  Parabolic.Graph.pointMap.hasFDerivAt.comp_hasDerivWithinAt z.1
    ((hasDerivWithinAt_const z.1 (times 2) z.2).prodMk (h.time.derivative z.1 hz.1 z.2))

theorem inverse_coordinate (hz : z ∈ box 2) :
    Parabolic.Graph.phase 0 (times 2) f (Φ f z) = z.1 ∧
    cartesian h.cap f dt Prod.fst (point 0 1) z = (dt z)⁻¹ := by
  refine ⟨h.phase_value hz,?_⟩
  rw [cartesian,hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
    (box_unique h.cap_pos z (box_mono h.le_cap hz)),Continuity.direction_vertical]
  rfl

theorem endpoint_jets (l : List Ambient) :
    ContinuousOn (Continuity.jet h.cap f dt (Prod.fst : Label → ℝ) l) (box 2) :=
  h.continuous_jet contDiffOn_fst l

theorem tangent_columns (hz : z ∈ box 2) (i : Fin 2) :
    fderiv ℝ (fun y => Φ f (z.1,y)) z.2 (axis i) = Parabolic.Graph.X (slope f z) i :=
  (((h.spatial_regular.contDiff_graph hz.1).differentiable one_ne_zero z.2).hasFDerivAt.hasLineDerivAt
    (axis i)).unique (h.spatial_regular.graph_derivative hz.1 z.2 i)

theorem density_continuous (hg : Continuous g) : ContinuousOn (rho g f) (box 2) := by
  have hG := hg.comp_continuousOn (h.graph_smooth.continuousOn.mono (box_mono h.le_cap))
  have hs := h.smooth_slope.continuousOn.mono (box_mono h.le_cap)
  have he (i j : Fin 2) : ContinuousOn (fun z => Parabolic.Graph.metric g f z i j) (box 2) := by
    have hc (i : Fin 2) : ContinuousOn (fun z => Parabolic.Graph.X (slope f z) i) (box 2) :=
      Parabolic.Graph.pointMap.continuous.comp_continuousOn
        (continuousOn_const.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hs))
    simp only [Parabolic.Graph.metric,Parabolic.Graph.gamma,Matrix.of_apply,RicciCoordinates.form_apply]
    exact continuousOn_finsetSum _ fun i' _ => continuousOn_finsetSum _ fun j' _ =>
      ((RicciCoordinates.coord i' j').continuous.comp_continuousOn hG).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i').continuous.comp_continuousOn (hc i)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j').continuous.comp_continuousOn (hc j)))
  unfold rho
  simp only [Matrix.det_fin_two]
  exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).sqrt

variable {E : Type*} [NormedAddCommGroup E] {G : Label → E} {p : ℝ≥0∞}

theorem lower_area (hg : Continuous g) (hG : ContinuousOn G (box 2))
    (h₁ : 1 ≤ p) (h₂ : p < ⊤) :
    LowerSemicontinuous (fun t : times 2 =>
      eLpNorm (fun y => G (t,y)) p (area g f t)) :=
  lower hG (density_continuous h hg) h₁ h₂

theorem leaf_all (hg : Continuous g) (hG : ContinuousOn G (box 2))
    (h₁ : 1 ≤ p) (h₂ : p < ⊤) {M : ℝ≥0∞}
    (hm : ∀ᵐ s ∂PlanarHeat.measure 2, eLpNorm (fun y => G (s,y)) p (area g f s) ≤ M)
    {s : ℝ} (hs : s ∈ times 2) :
    eLpNorm (fun y => G (s,y)) p (area g f s) ≤ M :=
  all_times (Y := fun t => eLpNorm (fun y => G (t,y)) p (area g f t))
    (lower_area h hg hG h₁ h₂) hm hs

end Curvature.Initial.SelectedStrip
