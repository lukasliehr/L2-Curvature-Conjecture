import Curvature.Initial.GluedLeaves.Borel

/-!
# Every glued level and the global graph diffeomorphism

The same scalar comparison constant controls the graph derivative
and both quadratic form bounds. The Borel choice uses rotations
of positive determinant, while the pointwise graph works in every
orthogonal frame with the prescribed last column.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

structure Result (g : Field) (u : Seed) (C ε : ℝ) : Prop where
  lower : 4 ≤ C
  small : C*ε ≤ 1/4
  metric : Inversion.Metric g
  comparable : ∀ x, EntireGraph.Comparable (g x)
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ u
  close : ∀ w x, ‖Optical.Dx u w x - innerSL ℝ w.val‖ ≤ C*ε
  exterior : ∀ w x, 3/2 ≤ ‖x‖ → u (x,w) = ⟪x,w.val⟫
  data : ∀ w (Q : Matrix3), Qᵀ*Q = 1 → euclideanOperator Q (axis 2) = w.val →
    GlobalHeight.Data Q (slice u w) (3/8 * (C*ε))

namespace Result
variable (h : Result g u C ε) {Q : Matrix3}
include h

theorem regular (w : Sphere) (x : Ambient) : Optical.Dx u w x ≠ 0 := by
  intro he
  have hh := (h.close w x).trans h.small
  rw [he,zero_sub,norm_neg,innerSL_apply_norm,Local.Rotation.unit] at hh
  norm_num at hh

theorem rotation : (∀ w, (frame.Q w).det = 1) ∧ Borel u frame :=
  ⟨orientation,borel_maps frame measurable_frame h.smooth.continuous
    (fun w => h.data w _ (frame.orthogonal w) (frame.last w))⟩

variable (hQ : Qᵀ*Q = 1) (hw : euclideanOperator Q (axis 2) = w.val)
include hQ hw

theorem bounds (s : ℝ) (y : Plane) :
    ‖classicalGradient (fun z => height Q (slice u w) (s,z)) y‖ +
      |deriv (fun t => height Q (slice u w) (t,y)) s - 1| ≤ C*ε :=
  ((h.data w Q hQ hw).bounds s y).trans_eq (by ring)

theorem pullback (z d : Label) :
    let X := Y Q (slice u w)
    C⁻¹ * (d.1^2 + ‖d.2‖^2) ≤ form (g (X z)) (fderiv ℝ X z d) (fderiv ℝ X z d) ∧
    form (g (X z)) (fderiv ℝ X z d) (fderiv ℝ X z d) ≤ C * (d.1^2 + ‖d.2‖^2) := by
  obtain ⟨hl,hu⟩ := (h.data w Q hQ hw).pullback h.comparable z d
  have he : C⁻¹ ≤ 1/4 := by
    rw [one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) h.lower) (by norm_num)).mpr h.lower
  exact ⟨(mul_le_mul_of_nonneg_right he (by positivity)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right h.lower (by positivity))⟩

def coordinates : Bounds.Coordinates u w where
  Q := Q
  orthogonal := hQ
  vertical := hw
  height := height Q (slice u w)
  smooth := (h.data w Q hQ hw).smooth_height
  chart := (h.data w Q hQ hw).diffeo
  graph _ _ := rfl
  level := (h.data w Q hQ hw).level
  slope s y := by
    have hh := (h.bounds hQ hw s y).trans h.small
    rw [EntireGraph.norm_gradient] at hh
    linarith only [hh,abs_nonneg (deriv (fun t => height Q (slice u w) (t,y)) s - 1)]
  speed s y := by
    have hh := (h.bounds hQ hw s y).trans h.small
    have he := abs_le.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans hh)
    exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem level (s : ℝ) :
    Set.range (fun y => Y Q (slice u w) (s,y)) = {x | u (x,w) = s} :=
  (h.coordinates hQ hw).range s

theorem diffeo :
    ∃ e : Label ≃ₘ^∞⟮𝓘(ℝ,Label),𝓘(ℝ,Ambient)⟯ Ambient,
      ⇑e = Y Q (slice u w) ∧ ⇑e.symm = inverse Q (slice u w) :=
  ⟨(h.data w Q hQ hw).diffeo,rfl,rfl⟩

omit hQ hw in
def graphData (B : Frame) : Bounds.GraphData g u :=
  ⟨⟨h.metric,h.smooth,fun x w => h.regular w x⟩,h.comparable,
    fun w => h.coordinates (B.orthogonal w) (B.last w)⟩

end Result
end Curvature.Initial.GluedLeaves
