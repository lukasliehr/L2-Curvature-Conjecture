import Curvature.Initial.OverlapCoefficients.Rotation

/-!
# The shell perturbation in the graph coefficient variables

The first spatial derivative costs one additional ambient order.
All estimates here precede the choice of a smallness threshold.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients.Sample
open Curvature.Graph (JetBound)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)
open Local (rotate conjugate)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} (p : Parameters S)

def physicalCenter (s : Sample p) := s.center s.base

theorem perturbation (n : ℕ) :
    JetBound n (physicalCenter p) η (fun s y => s.d.g y - 1) :=
  physical (x := physicalCenter p) (p := p) (fun s => s.d) (fun s y => s.d.g y - 1)
    (fun s => s.d.smooth_metric.sub contDiff_const)
    in_shell (fun _ _ => le_self_add) n

theorem metric (n : ℕ) :
    JetBound n (base : Sample p → Domain) η (fun s y => s.field y (position y.1) - 1) := by
  have hh := JetBound.comp (x := base) (u := center) (perturbation p n) (centers p n)
  refine ((conjugates p n).act hh).congr fun s => ?_
  filter_upwards [s.valid] with y hy
  rw [Function.comp_apply,map_sub]
  have hid : conjugate (s.rotation y) 1 = 1 := by
    change (s.rotation y)ᵀ * 1 * s.rotation y = 1
    rwa [mul_one]
  rw [hid]
  rfl

theorem metric_derivative (n : ℕ) :
    JetBound n (base : Sample p → Domain) η
      (fun s y => fderiv ℝ (s.field y) (position y.1)) := by
  let L := ContinuousLinearMap.compL ℝ Ambient Ambient (Mat 3)
  let M := ContinuousLinearMap.compL ℝ Ambient (Mat 3) (Mat 3)
  have hh := JetBound.comp (x := base) (u := center)
    (perturbation p (n+1)).derivative (centers p n)
  have ht := JetBound.fixed L hh ((rotations p n).post action)
  refine (((conjugates p n).post M).act ht).congr fun s => .of_forall fun y => ?_
  apply ContinuousLinearMap.ext
  intro v
  change _ = fderiv ℝ (rotate (s.rotation y) s.d.g) (position y.1) v
  rw [Continuity.Rotation.derivative _ s.d.smooth_metric]
  have he : fderiv ℝ (fun x => s.d.g x - 1) (s.center y) = fderiv ℝ s.d.g (s.center y) :=
    ((s.d.smooth_metric.differentiable (by simp) _).hasFDerivAt.sub_const _).fderiv
  simp only [Function.comp_apply,he]
  rfl

theorem tensor (n : ℕ) :
    JetBound n (base : Sample p → Domain) η (fun s y => s.second y (position y.1)) := by
  have hk : JetBound n (physicalCenter p) η (fun s => s.d.k) :=
    physical (x := physicalCenter p) (p := p) (fun s => s.d) (fun s => s.d.k)
      (fun s => s.d.smooth_second)
      in_shell (fun _ _ => le_add_self) n
  exact (conjugates p n).act (JetBound.comp (x := base) (u := center) hk (centers p n))

theorem error (n : ℕ) :
    JetBound n (base : Sample p → Domain) η (fun s y => s.joint y - s.background y) := by
  have hz : JetBound n (base : Sample p → Domain) η (fun _ _ => (0 : Plane)) :=
    constant_jet n (fun _ => ENNReal.toReal_nonneg) zero_le_one
      (fun s => by rw [norm_zero,one_mul]; exact ENNReal.toReal_nonneg)
  have ht := ((metric p n).prod ((metric_derivative p n).prod ((tensor p n).prod hz))).post pack
  refine ht.congr fun s => .of_forall fun y => ?_
  change _ = pack (state (s.field y) (s.second y) y.1) - pack (flat y.1.2.2)
  rw [← map_sub]
  simp only [state,flat,Prod.mk_sub_mk,sub_zero,sub_self]

theorem background_jets (n : ℕ) :
    JetBound n (base : Sample p → Domain) (fun _ => 1) background := by
  let L := slopeL ∘L ContinuousLinearMap.fst ℝ Source Plane
  have hs := JetBound.linear (g := fun _ : Sample p => L) (x := base)
    (show (0:ℝ) ≤ 1/2 by norm_num) (norm_nonneg L) (fun _ => le_rfl) slope n
  let Y := Mat 3 × (Ambient →L[ℝ] Mat 3) × Mat 3
  let e : Y := (1,0,0)
  have he : JetBound n (base : Sample p → Domain) (fun _ => 1) (fun _ _ => e) :=
    constant_jet n (fun _ => zero_le_one) (norm_nonneg e) (fun _ => (mul_one _).symm.le)
  exact ((he.post (ContinuousLinearMap.fst ℝ _ _)).prod
    ((he.post (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)).prod
      ((he.post (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)).prod hs))).post pack

end Curvature.Initial.OverlapCoefficients.Sample
