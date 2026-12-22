import Curvature.Initial.Cap.Outer

/-!
# Outer estimates on the actual fields of a regular phase

Use the same constant for both the auxiliary and physical metrics.
All row norms here use the exterior starting at radius 11/16, including
the whole boundary sphere.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold ENNReal
noncomputable section

namespace Curvature.Initial.ShellOuter
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (Frame frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (Phase Chosen Result actual V F band region)
open Sobolev (directional classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D C η : ℝ}
    {g k : Field} {u : Seed} {w : Sphere}

structure Control (r : Bounds.Regular g u) (k : Field) (C η : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (actual g k u) Cap.Outer.Ω
  homogeneous : Cap.Outer.Homogeneous (actual g k u)
  phase : ∃ D, Phase D η u
  result : Result g k u C η
  nonneg : 0 ≤ C*η

def constant (p : Parameters A) (D : ℝ) :=
  (Cap.Outer.outer_integrals p (le_max_left 1 D)).2.choose

theorem constant_one (p : Parameters A) (D : ℝ) : 1 ≤ constant p D :=
  (Cap.Outer.outer_integrals p (le_max_left 1 D)).2.choose_spec.1

theorem control (hd : 1 ≤ D) (d : CutoffInput p) (hs : d.d.η.toReal ∈ Ioc (0:ℝ) 1)
    (h : Phase D d.d.η.toReal u) (r : Bounds.Regular g u) (hc : Chosen d g k) :
    Control r k (constant p D) d.d.η.toReal := by
  have hh : Phase (max 1 D) d.d.η.toReal u := by rwa [max_eq_right hd]
  exact ⟨h.smooth_output hc.data.2 hc.data.1.metric hc.data.1.tensor,h.homogeneous g k,
    ⟨D,h⟩,(Cap.Outer.outer_integrals p (le_max_left 1 D)).2.choose_spec.2 d hs u hh g k hc,
    mul_nonneg (zero_le_one.trans (constant_one p D)) hs.1.le⟩

namespace Control
variable {r : Bounds.Regular g u} (h : Control r k C η)
include h

theorem V_le (b : Frame w) {x : Ambient} (hx : x ∈ region) :
    ‖V b (actual g k u) x‖ ≤ C*η := by
  have he : ‖V b (actual g k u) x‖ₑ ≤ ENNReal.ofReal (C * η) :=
    (le_iSup₂_of_le x hx le_rfl).trans (le_self_add.trans (le_self_add.trans (h.result.exterior b)))
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff h.nonneg] at he

theorem F_le (b : Frame w) {x : Ambient} (hx : x ∈ region) :
    ‖F b (actual g k u) x‖ ≤ C*η := by
  have he : ‖F b (actual g k u) x‖ₑ ≤ ENNReal.ofReal (C * η) :=
    (le_iSup₂_of_le x hx le_rfl).trans (le_add_self.trans (le_self_add.trans (h.result.exterior b)))
  rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff h.nonneg] at he

theorem volume_le (b : Frame w) :
    eLpNorm (F b (actual g k u)) 2 (volume.restrict region) ≤ ENNReal.ofReal (C * η) := by
  rw [← Cap.Outer.L2_eq volume (Cap.Outer.smooth_F h.smooth b).continuous]
  exact le_add_self.trans (h.result.exterior b)

theorem graph_le (b : Frame w) {Q : RicciCoordinates.Mat 3} (hQ : Qᵀ * Q = 1)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ y, ‖fderiv ℝ f y‖ ≤ 1/2) :
    eLpNorm (F b (actual g k u)) 2 ((EntireGraph.area Q g f).restrict region) ≤
      ENNReal.ofReal (C * η) := by
  rw [← Cap.Outer.L2_eq _ (Cap.Outer.smooth_F h.smooth b).continuous]
  exact h.result.graph b Q hQ f hf hs

end Control

end Curvature.Initial.ShellOuter
