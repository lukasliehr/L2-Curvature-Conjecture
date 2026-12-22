import Curvature.Initial.CapIncrements.Metric
import Curvature.Initial.CapIncrements.Difference
import Curvature.Initial.CapIncrements.Inverse
import Curvature.Initial.Rows.Directions

/-!
# Direction variables along cap charts

Both orientations obey the same estimates. The row input has
a point on a neighbourhood of each disk point because the
unscaled separation there is strictly positive.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def evaluate (Q : Rows.Value) (P : Pair) (x : Space)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (w z : Sphere) : ℂ :=
  if hh : 0 < P.G.h w z x then
    Q ⟨Rows.onCaps P w z h₁ h₂,x,⟨mem_univ _,hh⟩⟩
  else 0

theorem evaluate_eq (Q : Rows.Value) (P : Pair) (x : Space)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap) :
    evaluate Q P x h₁ h₂ w z = Q (Rows.atCaps P hw hz h₁ h₂ x) := by
  rw [evaluate,dif_pos (P.h_pos hw hz x)]
  rfl

structure Curve (P : Pair) (x : Space) where
  w : Plane → Sphere
  z : Plane → Sphere
  hw : ∀ t ∈ closedBall (0:Plane) P.caps.c, w t ∈ P.pair.left.cap
  hz : ∀ t ∈ closedBall (0:Plane) P.caps.c, z t ∈ P.pair.right.cap
  left : Bound P.caps.c (normalCost P.C₁) (fun t => P.G.N (w t) x)
  right : Bound P.caps.c (normalCost P.C₁) (fun t => P.G.N (z t) x)
  divided : Bound P.caps.c (differenceCost P.C₁ P.c₀ P.c₂)
    (fun t => P.d⁻¹ • (P.G.N (w t) x - P.G.N (z t) x))

def sCost (C₁ : ℝ) := formCost (normalCost C₁)
def SCost (C₁ c₀ c₂ : ℝ) := 4 * formCost (differenceCost C₁ c₀ c₂) * 1
def HCost (C₁ c₀ c₂ : ℝ) := 4 * SCost C₁ c₀ c₂ * (1 + sCost C₁)
def UCost (C₁ c₀ c₂ : ℝ) :=
  4 * (4 * 2 * SCost C₁ c₀ c₂) * normalCost C₁ + differenceCost C₁ c₀ c₂

namespace Curve

variable {P : Pair} {x : Space} (A : Curve P x)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)

def onLeft (P : Pair) (h : CapTests.NormalHessian P.G P.C₁) (x : Space)
    (b : Frame P.pair.left.center) {z : Sphere} (hz : z ∈ P.pair.right.cap) : Curve P x :=
  ⟨omega P.caps b,fun _ => z,fun _ => omega_mem P.caps b,fun _ _ => hz,normal_bound P h x b,
    Bound.constant_space ((norm_normal P.G x z).trans (normalCost_ge P.C₁_ge)),
    left_bound P h x b hz⟩

def onRight (P : Pair) (h : CapTests.NormalHessian P.G P.C₁) (x : Space)
    (b : Frame P.pair.right.center) {w : Sphere} (hw : w ∈ P.pair.left.cap) : Curve P x :=
  ⟨fun _ => w,omega P.caps b,fun _ _ => hw,fun _ => omega_mem P.caps b,
    Bound.constant_space ((norm_normal P.G x w).trans (normalCost_ge P.C₁_ge)),
    normal_bound P h x b,right_bound P h x b hw⟩

abbrev D (t : Plane) := P.G.pair (A.w t) (A.z t) l₁ l₂ h₁ h₂

theorem s_bound : Bound P.caps.c (sCost P.C₁) (fun t => P.G.s (A.w t) (A.z t) x) :=
  A.left.metric A.right P.G x

theorem positive {t : Plane} (ht : t ∈ closedBall (0:Plane) P.caps.c) :
    ∀ᶠ u in 𝓝 t, 0 < P.G.h (A.w u) (A.z u) x := by
  have hs := (A.s_bound.smooth t ht).continuousAt
  have hh : ContinuousAt (fun u => P.G.h (A.w u) (A.z u) x) t :=
    continuousAt_const.sub (hs.pow 2)
  exact hh.eventually (lt_mem_nhds (P.h_pos (A.hw t ht) (A.hz t ht) x))

theorem S_bound :
    Bound P.caps.c (SCost P.C₁ P.c₀ P.c₂) (fun t => (A.D h₁ h₂ t).S P.d x) := by
  refine ((A.divided.metric A.divided P.G x).mul
    (Bound.const (show ‖(1/2:ℝ)‖ ≤ 1 by norm_num))).congr ?_
  intro t ht
  filter_upwards [A.positive ht] with u hu
  rw [(A.D h₁ h₂ u).S_pair P.d_pos ⟨mem_univ _,hu⟩,div_eq_mul_inv,one_div]
  rfl

theorem H_bound :
    Bound P.caps.c (HCost P.C₁ P.c₀ P.c₂) (fun t => (A.D h₁ h₂ t).H P.d x) := by
  simp only [Double.Data.H_eq]
  exact (A.S_bound h₁ h₂).mul ((Bound.const (show ‖(1:ℝ)‖ ≤ 1 by norm_num)).add A.s_bound)

theorem invH_bound :
    Bound P.caps.c (invCost (HCost P.C₁ P.c₀ P.c₂) P.c₁)
      (fun t => ((A.D h₁ h₂ t).H P.d x)⁻¹) :=
  (A.H_bound h₁ h₂).inv P.p3.positive.2.1 fun t ht =>
    (le_div_iff₀ (sq_pos_of_pos P.d_pos)).mpr
      (P.p3.bounds x (A.w t) (A.hw t ht) (A.z t) (A.hz t ht)).2.1

theorem U₁_bound (i : Fin 3) :
    Bound P.caps.c (UCost P.C₁ P.c₀ P.c₂) (fun t => (A.D h₁ h₂ t).U₁ P.d x i) := by
  simp only [Double.Data.U₁_eq _ P.d_pos,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  exact (((Bound.const (show ‖P.d‖ ≤ 2 by rw [Real.norm_of_nonneg P.d_pos.le]; exact P.d_le)).mul
    (A.S_bound h₁ h₂)).mul (A.left.component i)).sub (A.divided.component i)

theorem U₂_bound (i : Fin 3) :
    Bound P.caps.c (UCost P.C₁ P.c₀ P.c₂) (fun t => (A.D h₁ h₂ t).U₂ P.d x i) := by
  simp only [Double.Data.U₂_eq _ P.d_pos,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simp_rw [add_comm ((A.D h₁ h₂ _).R P.d x i)]
  exact (((Bound.const (show ‖P.d‖ ≤ 2 by rw [Real.norm_of_nonneg P.d_pos.le]; exact P.d_le)).mul
    (A.S_bound h₁ h₂)).mul (A.right.component i)).add (A.divided.component i)

end Curve
end Curvature.Initial.CapIncrements
