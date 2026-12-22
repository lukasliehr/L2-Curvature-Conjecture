import Curvature.Initial.PhysicalSeed.Normal
import Curvature.Optical.NormalData.Phase

/-!
# The prescribed null covector and the future-positive choice of optical phase
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

/-- Prescribed derivative along the future unit normal of the slice. -/
def rate (g : Field) (u : Seed) (σ : Sign) (w : Sphere) (x : Space) :=
  -σ.val * c g u σ (x,w)

def futureRate (g : Field) (u : Seed) (σ : Sign) (w : Sphere) (x : Space) :=
  -σ.val * rate g u σ w x

def oriented (u : Seed) (σ : Sign) (w : Sphere) (x : Space) :=
  -σ.val * p u σ (x,w)

theorem null (σ : Sign) : -(rate g u σ w x)^2 + (c g u σ (x,w))^2 = 0 := by
  rcases signs σ with rfl|rfl <;> simp [rate,plus,minus]

theorem future (σ : Sign) : futureRate g u σ w x = c g u σ (x,w) := by
  rcases signs σ with rfl|rfl <;> simp [futureRate,rate,plus,minus]

/-- The seed prescription agrees with the normal equation whenever
a slab with these initial values is given. -/
theorem prescribed {B : Optical.NormalBounds} (D : Optical.NormalData B)
    {σ : Sign} {J : Set ℝ} {V : Optical.NormalData.Family} (hV : D.Phase σ J V)
    (hg : ∀ x, D.g (0,x) = g x) (w : Sphere) (x : Space) :
    D.Tu J V 0 x w = rate g D.a σ w x := by
  have he := (D.equation_iff σ hV.window hV.smooth).mp hV.equation
  rw [he 0 hV.window.start,Optical.NormalData.grad,
    D.length_eq (hV.window.subset hV.window.start),Optical.NormalData.momentum,hV.initial,
    Optical.NormalData.G,hg,rate,c,Inversion.square,Parabolic.Graph.form_inner]
  rfl

variable (σ : Sign) (H : Bounds.Regular g (p u σ)) (w : Sphere)

/-- The optical convention uses the negative spatial gradient divided
by the positive time derivative. -/
def opticalN (x : Space) :=
  -(futureRate g u σ w x)⁻¹ • H.cartesian.grad (oriented u σ w) x

def opticalProjection (x v : Space) :=
  v - H.cartesian.dot x (opticalN σ H w x) v • opticalN σ H w x

def opticalForm (x v z : Space) :=
  H.cartesian.dot x (H.cartesian.nabla (opticalN σ H w) x (opticalProjection σ H w x v))
    (opticalProjection σ H w x z)

theorem optical_normal (x : Space) :
    opticalN σ H w x = σ.val • H.N w x := by
  have he : fderiv ℝ (oriented u σ w) x =
      -σ.val • fderiv ℝ (H.phase w).u x :=
    (((H.phase w).diff (mem_univ x)).hasFDerivAt.const_smul (-σ.val)).fderiv
  rw [opticalN,future,normal σ H w x,Double.Metric.grad,Chart.scalarGradient,he,map_smul,
    smul_smul,smul_smul,neg_mul_neg,mul_comm]
  rfl

theorem optical_projection (x v : Space) :
    opticalProjection σ H w x v = H.project w x v := by
  have he : σ.val * σ.val = 1 := by rcases signs σ with rfl|rfl <;> norm_num [plus,minus]
  rw [opticalProjection,optical_normal,Bounds.Regular.project,Double.Phase.project_apply,
    map_smul,_root_.smul_apply,smul_eq_mul,smul_smul,mul_right_comm,he,one_mul]

theorem optical_derivative (x v : Space) :
    H.cartesian.nabla (opticalN σ H w) x v =
      σ.val • H.cartesian.nabla (H.N w) x v := by
  have hh : DifferentiableAt ℝ (H.N w) x :=
    ((H.phase w).normal_regular.contDiffAt (show H.cartesian.Ω ∈ 𝓝 x from univ_mem)).differentiableAt
      (by norm_num)
  have he : fderiv ℝ (opticalN σ H w) x = σ.val • fderiv ℝ (H.N w) x := by
    rw [show opticalN σ H w = fun y => σ.val • H.N w y from funext (optical_normal σ H w)]
    exact (hh.hasFDerivAt.const_smul σ.val).fderiv
  rw [Double.Metric.nabla_apply,Double.Metric.nabla_apply,he,optical_normal,
    _root_.smul_apply,map_smul,smul_add]

theorem optical_form (x v z : Space) :
    opticalForm σ H w x v z = σ.val * H.theta w x v z := by
  rw [opticalForm,optical_projection,optical_projection,optical_derivative,
    map_smul,_root_.smul_apply]
  rfl

end Curvature.Initial.PhysicalSeed
