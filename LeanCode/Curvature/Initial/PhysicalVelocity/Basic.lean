import Curvature.Initial.PhysicalTransfer
import Curvature.Initial.Coercivity.Setting
import Curvature.Initial.Bounds.Norms
import Curvature.FIO.Coercivity.Inputs

/-!
# Data of the physical velocity estimate

Theorem `st:physical-metric:word-transfer:estimate`. The two
metrics agree on an open ball. Only the exterior quantities
of the signed phase have quantitative regularity hypotheses.
The polar derivative slots and Cartesian slots are square sums.
The metric input size retains its extended value until the
smallness hypothesis is imposed.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Amplitude q c δ)
open Sobolev (axis)

abbrev I := Fin 3

def d (g h : Field) := (δ g h).toReal

def speed (g h : Field) (u : Seed) (σ : Sign) (z : Space × Sphere) :=
  c g u σ z - c h u σ z

def correction (g h : Field) (u : Seed) (σ : Sign) : Amplitude :=
  fun z => (speed g h u σ z : ℂ)

def dq (u : Seed) (σ : Sign) (x : Space) (w : Sphere) (i : I) :=
  fderiv ℝ (fun y => q u σ (y,w)) x (axis i)

def derivative (u : Seed) (σ : Sign) (x : Space) (w : Sphere) : EuclideanSpace ℝ (I × I) :=
  WithLp.toLp 2 fun i => dq u σ x w i.1 i.2

def angular {ι : Type*} [Fintype ι] (F : Sphere → EuclideanSpace ℝ ι) (w : Sphere) (j : ℕ) :=
  Bounds.length (CapArea.frame w) (Bounds.jets F j w)

structure Outer (A : ℝ) (u : Seed) (σ : Sign) : Prop where
  length : ∀ x : Space, 3/4 ≤ ‖x‖ → ∀ w : Sphere, ‖q u σ (x,w)‖ ∈ Icc (3/4:ℝ) (5/4)
  derivatives : ∀ x : Space, 3/4 ≤ ‖x‖ → ∀ w : Sphere,
    (∑ j ∈ Finset.range 3, (angular (fun z => q u σ (x,z)) w j +
      angular (derivative u σ x) w j)) ≤ A

structure Input (g h : Field) (u : Seed) : Prop where
  data : Inversion.Data g h u (3/2)
  comparison : Annulus.Defects.comparison h
  agreement : EqOn g h (Metric.ball 0 (3/4))
  small : δ g h ≤ 1/128

variable {g h : Field} {u : Seed} {σ : Sign} {A : ℝ}

theorem d_nonneg (g h : Field) : 0 ≤ d g h := ENNReal.toReal_nonneg

namespace Input
variable (D : Input g h u)
include D

theorem finite : δ g h ≠ ⊤ := ne_of_lt (D.small.trans_lt (by finiteness))

theorem size : ENNReal.ofReal (d g h) = δ g h := ENNReal.ofReal_toReal D.finite

theorem d_le : d g h ≤ 1/128 := by
  refine (ENNReal.toReal_mono (by finiteness) D.small).trans ?_
  norm_num

theorem correction_smooth (σ : Sign) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (correction g h u σ) := by
  have ha := Inversion.amplitude_smooth D.data D.data.physical σ
  have hb := Inversion.amplitude_smooth D.data D.data.background σ
  unfold correction
  simpa only [speed,Complex.ofReal_sub] using ha.sub hb

theorem inner_zero (σ : Sign) {x : Space} (hx : ‖x‖ < 3/4) (w : Sphere) :
    correction g h u σ (x,w) = 0 := by
  have he := D.agreement (mem_ball_zero_iff.mpr hx)
  simp [correction,speed,c,Inversion.square,Inversion.G,he]

theorem inner_partial_zero (σ : Sign) {x : Space} (hx : ‖x‖ < 3/4) (w : Sphere) (i : I) :
    Differentiate.partialX i (correction g h u σ) (x,w) = 0 := by
  have he : (fun y => correction g h u σ (y,w)) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono
      fun _ hy => D.inner_zero σ hy w
  exact (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis i)).trans (by simp)

end Input
end Curvature.Initial.PhysicalVelocity
