import Curvature.Initial.OverlapCylinder.Basic

/-!
# The closed backward cylinder and its strict shell margin

Use the cylinders of the interior maximum lemma, retaining the
closed top face. The displacement bound allows arbitrary vertical
perturbations up to twice the common height bound.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCylinder
open Parabolic.Graph (Field Ambient Label Plane Φ point slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event Q D)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Continuity (times box Prefix)
open Extension.Classical (Setup Matrix3)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedStrip (Preparation)

set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {f dt : Label → ℝ} {M η : ℝ} {z z₀ : Event} {x : Ambient}

theorem ell_pos : 0 < ℓ := by norm_num [ℓ]

theorem center_mem (z₀ : Event) : z₀ ∈ Q z₀ ℓ :=
  ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,mem_closedBall_self ell_pos.le⟩

private theorem point_sub (y v : Plane) (t s : ℝ) :
    point y t - point v s = point (y-v) (t-s) :=
  (map_sub Parabolic.Graph.pointMap (y,t) (v,s)).symm

private theorem point_norm (y : Plane) (t : ℝ) :
    ‖point y t‖ ≤ ‖y‖ + |t| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Parabolic.Graph.point_norm_sq,add_sq,sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

private theorem vertical_le (z : Label) : |f z| ≤ ‖Φ f z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,Φ,Parabolic.Graph.point_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem displaced (h₀ : |remainder f z₀| ≤ M*η) (hs : M*η ≤ 1/128)
    (hz : z ∈ Q z₀ ℓ) {b : ℝ} (hb : |b| ≤ 2*M*η) :
    ‖point z.2 (z.1+b) - Φ f z₀‖ < 1/16 := by
  have hy : ‖z.2-z₀.2‖ ≤ ℓ := by rw [← dist_eq_norm]; exact hz.2
  have ht : |z.1-z₀.1| ≤ ℓ^2 :=
    abs_le.mpr ⟨by linarith only [hz.1.1],by linarith only [hz.1.2,sq_nonneg ℓ]⟩
  have hv : |z.1+b-f z₀| ≤ |z.1-z₀.1|+|b|+|remainder f z₀| := by
    rw [show z.1+b-f z₀ = (z.1-z₀.1+b) - remainder f z₀ by unfold remainder; ring]
    exact (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
  rw [Φ,point_sub]
  refine (point_norm _ _).trans_lt ?_
  linarith only [hy,ht,hv,hb,h₀,hs,show ℓ+ℓ^2+3/128 < 1/16 by norm_num [ℓ]]

theorem shell_of_close {a x : Ambient} (hx : x ∈ shell) (h : ‖a-x‖ < 1/16) :
    5/8 < ‖a‖ ∧ ‖a‖ < 2 := by
  have he := abs_lt.mp ((abs_norm_sub_norm_le a x).trans_lt h)
  constructor <;> linarith only [he.1,he.2,hx.1,hx.2]

structure Cylinder (f : Label → ℝ) (M η : ℝ) (z₀ : Event) : Prop where
  center : |z₀.1| < 13/8
  interior : Q z₀ ℓ ⊆ strip (Ioo (-2:ℝ) 2)
  close : ∀ z ∈ Q z₀ ℓ, ∀ b : ℝ, |b| ≤ 2*M*η →
    ‖point z.2 (z.1+b) - Φ f z₀‖ < 1/16
  shell : ∀ z ∈ Q z₀ ℓ, ∀ b : ℝ, |b| ≤ 2*M*η →
    5/8 < ‖point z.2 (z.1+b)‖ ∧ ‖point z.2 (z.1+b)‖ < 2

theorem Result.cylinder (h : Result f dt M η) (hz₀ : z₀ ∈ box 2) (hx : Φ f z₀ ∈ shell) :
    Cylinder f M η z₀ := by
  have hb := h.value hz₀
  have ht : |z₀.1| < 13/8 := by
    have hu := abs_le.mp ((vertical_le z₀).trans hx.2)
    have hv := abs_le.mp (hb.trans h.small)
    unfold remainder at hv
    exact abs_lt.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩
  refine ⟨ht,?_,fun _ hz _ he => displaced hb h.small hz he,
    fun _ hz _ he => shell_of_close hx (displaced hb h.small hz he)⟩
  intro z hz
  have hs : ℓ^2 < 1/8 := by norm_num [ℓ]
  exact ⟨⟨by linarith only [(abs_lt.mp ht).1,hz.1.1,hs],
    by linarith only [(abs_lt.mp ht).2,hz.1.2]⟩,trivial⟩

namespace Cylinder
variable (h : Cylinder f M η z₀)
include h

theorem box_subset : Q z₀ ℓ ⊆ box 2 :=
  h.interior.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)

theorem evaluated (hr : Result f dt M η) (hz : z ∈ Q z₀ ℓ) :
    5/8 < ‖point z.2 (z.1+remainder f z)‖ ∧
    ‖point z.2 (z.1+remainder f z)‖ < 2 ∧ ‖slope f z‖ ≤ 1/2 := by
  have hv := hr.value (h.box_subset hz)
  have he := h.shell z hz (remainder f z) (by linarith only [hv,abs_nonneg (remainder f z)])
  exact ⟨he.1,he.2,(hr.gradient (h.box_subset hz)).trans (hr.small.trans (by norm_num))⟩

theorem rotated {R : Matrix3} (hR : Rᵀ*R = 1) (hx : euclideanOperator R (Φ f z₀) = x)
    (hz : z ∈ Q z₀ ℓ) {b : ℝ} (hb : |b| ≤ 2*M*η) :
    ‖euclideanOperator R (point z.2 (z.1+b)) - x‖ < 1/16 := by
  rw [← hx,← map_sub,Local.norm_map hR]
  exact h.close z hz b hb

end Cylinder
end Curvature.Initial.OverlapCylinder
