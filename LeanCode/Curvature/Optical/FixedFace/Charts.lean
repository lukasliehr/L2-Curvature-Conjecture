import Curvature.Optical.FixedFace.Setting
import Curvature.Optical.Lapse.Bounds.Low
import Curvature.Optical.NormalizedPhase.Velocity
import Curvature.Optical.RayVariation.Construction

/-!
# The phase and the leaf charts of a fixed face

Definition `st:fm109-2:fixed-face-data`, the geometric part. The phase `U` of one angle is smooth
on the closed slab with `TU = -|∇U| < 0`. For each time a smooth diffeomorphism `Φ_t` of `ℝ × ℝ²`
onto the slice carries the first coordinate to U, moves with velocity nL, one sided at the caps,
and has induced metric between `K⁻¹e` and `Ke`. Joint smoothness is not assumed.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.FixedFace

open Angular (Sphere Space)
open Bel (ChartPoint ChartSpace)
open Heat.Plane (X)
open NormalData (Family)
open NormalizedPhase (Product)

variable {S Λ η K : ℝ}

section Fields

variable (B : Lapse.Data S Λ η) (U : ChartPoint → ℝ) (z : ChartPoint)

/-- The length of a slice vector. -/
def length (v : ChartSpace) : ℝ := √(B.g z v v)

/-- The slice gradient `∇U`. -/
def grad : ChartSpace := (B.g z).inverse (fderiv ℝ (fun x => U (z.1,x)) z.2)

/-- The null lapse `b = |∇U|⁻¹`. -/
def b : ℝ := (length B z (grad B U z))⁻¹

/-- The unit normal `V = b∇U` of the sections in the slice. -/
def V : ChartSpace := b B U z • grad B U z

/-- The null generator `L = T + V`. -/
def L : ChartPoint := B.T z + (0,V B U z)

/-- The incoming null vector `T - V`. -/
def Lbar : ChartPoint := B.T z - (0,V B U z)

end Fields

/-- The slab, the phase of one angle and the leaf charts of `st:fm109-2:fixed-face-data`. -/
structure Charts (B : Lapse.Data S Λ η) (K : ℝ) where
  small : η ≤ Lapse.provisionalThreshold Λ
  U : ChartPoint → ℝ
  smooth : Bel.ChartSmooth (Lapse.slab S) U
  optical : ∀ z ∈ Lapse.slab S, B.dT U z = -length B z (grad B U z)
  negative : ∀ z ∈ Lapse.slab S, B.dT U z < 0
  one_le : 1 ≤ K
  Φ : ℝ → (ℝ × X) ≃ₘ^∞⟮𝓘(ℝ,ℝ × X),𝓘(ℝ,ChartSpace)⟯ ChartSpace
  level : ∀ t ∈ Icc 0 S, ∀ w, U (t,Φ t w) = w.1
  velocity : ∀ t ∈ Icc 0 S, ∀ w, HasDerivWithinAt (fun r => ((r,Φ r w) : ChartPoint))
    (B.n (t,Φ t w) • L B U (t,Φ t w)) (Icc 0 S) t
  comparable : ∀ t ∈ Icc 0 S, ∀ w u : ℝ × X,
    K⁻¹ * (u.1^2 + ‖u.2‖^2) ≤ B.g (t,Φ t w) (fderiv ℝ (Φ t) w u) (fderiv ℝ (Φ t) w u) ∧
      B.g (t,Φ t w) (fderiv ℝ (Φ t) w u) (fderiv ℝ (Φ t) w u) ≤ K * (u.1^2 + ‖u.2‖^2)

namespace Charts

variable {B : Lapse.Data S Λ η} (C : Charts B K) {z : ChartPoint} (θ : Sphere)

/-- The phase as a family which does not depend on the angle. -/
def family : Family := fun z => C.U (z.1,z.2.1)

theorem grad_eq (z : ChartPoint) : (product B).grad C.family z θ = grad B C.U z := by
  rw [Product.grad,Product.slope,product_h]
  rfl

theorem length_eq (z : ChartPoint) (v : ChartSpace) : (product B).length z v = length B z v := by
  rw [Product.length,product_h]
  rfl

theorem b_eq (z : ChartPoint) : (product B).b C.family z θ = b B C.U z := by
  rw [Product.b,grad_eq,length_eq]
  rfl

theorem V_eq (z : ChartPoint) : (product B).V C.family z θ = V B C.U z := by
  rw [Product.V,b_eq,grad_eq]
  rfl

theorem L_eq (z : ChartPoint) : (product B).L C.family z θ = L B C.U z := by
  rw [Product.L,V_eq]
  rfl

theorem smooth_U : Slab.Smooth (Icc 0 S) C.U := smooth_of C.smooth

theorem U_diff (hz : z ∈ Lapse.slab S) :
    DifferentiableWithinAt ℝ C.U (Lapse.slab S) z :=
  (C.smooth_U.smooth z hz).differentiableWithinAt (by simp)

theorem TU_eq (hz : z ∈ Lapse.slab S) : (product B).TU C.family z θ = B.dT C.U z := by
  have h := ((product B).time_deriv (p := z) (C.U_diff hz)).derivWithin
    (uniqueDiffOn_Icc B.time.1 _ hz.1)
  have hT : B.T z = (B.n z)⁻¹ • ((1:ℝ),(0:ChartSpace)) := by simp [Lapse.Fields.T]
  rw [Lapse.Framed.dT,hT,map_smul,smul_eq_mul]
  exact congrArg ((B.n z)⁻¹ * ·) h

/-- The data of one angle as a normalized phase. -/
theorem phase : NormalizedPhase.Phase (product B) C.family where
  smooth := by
    refine NormalData.param_iff_angles.mpr fun ξ _ t ht x w _ _ => ?_
    exact (C.smooth_U (t,x) ⟨ht,mem_univ _⟩).precomp
      (a := fun q : ℝ × (ChartSpace × Angular.ChartPlane) => (q.1,q.2.1)) isOpen_univ
      (mem_univ _) (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
        fun _ hq => ⟨hq.1,mem_univ _⟩
  equation z hz θ := by
    rw [C.TU_eq θ hz,grad_eq,length_eq]
    exact C.optical z hz
  negative z hz θ := by
    rw [C.TU_eq θ hz]
    exact C.negative z hz

end Charts
end Curvature.Optical.FixedFace
