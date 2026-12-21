import Curvature.Registration.BallFlow.Section
import Curvature.Geometry.NormalProduct.Orbit

/-!
# Normal curves inside coordinate balls

`st:fd034-2:ball-flow`. Use the derivative in the increasing physical
clock, including at a terminal face. The argument works on arbitrary
closed subintervals of a physical slab and for any continuous radius
satisfying the strict margin along the prescribed segment.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.BallSection

open Harmonic (X)
open Temporal (Leaf Model)

variable {M : Type*} [TopologicalSpace M] {t : M → ℝ} {Z : M → X} {J : Time.Domain}
    {u v : ℝ} {ρ : ℝ → ℝ} {P : Model → M} (B : BallSection t Z P u v ρ)

def atTime (s : J) (hs : s.val ∈ Icc u v) (x : Metric.ball (0:X) (ρ s.val)) : Leaf J t s :=
  ⟨P (s.val,x.val),B.time hs (by simpa only [Metric.mem_ball,dist_zero_right] using x.property)⟩

def cut (s : J) (hs : s.val ∈ Icc u v) : Set (Leaf J t s) := range (B.atTime s hs)

theorem atTime_apply (s : J) (hs : s.val ∈ Icc u v) (x : Metric.ball (0:X) (ρ s.val)) :
    (B.atTime s hs x).val = P (s.val,x.val) := rfl

theorem mem_cut (s : J) (hs : s.val ∈ Icc u v) (p : Leaf J t s) :
    p ∈ B.cut s hs ↔ ‖Z p.val‖ < ρ s.val ∧ P (s.val,Z p.val) = p.val := by
  constructor
  · rintro ⟨x,rfl⟩
    have hx : ‖x.val‖ < ρ s.val := by simpa only [Metric.mem_ball,dist_zero_right] using x.property
    rw [atTime_apply,B.space hs hx]
    exact ⟨hx,rfl⟩
  · rintro ⟨hx,he⟩
    exact ⟨⟨Z p.val,by simpa using hx⟩,Subtype.ext he⟩

end Curvature.Registration.BallSection

namespace Curvature.Registration.Physical

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)

variable {u v : ℝ} {ρ : ℝ → ℝ} {P : Model → M} {Z : M → X} {L : ℝ}

def leafFlow (r s : J) : Leaf J t r ≃ₘ^∞⟮S,S⟯ Leaf J t s :=
  (h.slice r).symm.trans (h.slice s)

theorem leafFlow_apply (r s : J) (p : Leaf J t r) :
    (h.leafFlow r s p).val = F (s.val,(h.slice r).symm p) := rfl

theorem leafFlow_self (r : J) (p : Leaf J t r) : h.leafFlow r r p = p :=
  (h.slice r).apply_symm_apply p

include h in
theorem coordinate_velocity (hZ : MDifferentiable I S Z)
    (z : N) {s : ℝ} (hs : s ∈ J.carrier) :
    HasDerivWithinAt (fun r => Z (F (r,z)))
      (mvfderiv I Z (F (s,z)) (normalVelocity I g t (F (s,z))) : X) J.carrier s := by
  have H := h.param.orbit z
  have hd := (H.path.mdifferentiableOn one_ne_zero s hs).hasMFDerivWithinAt
  have hc : HasFDerivWithinAt (fun r => Z (F (r,z)))
      ((mvfderiv I Z (F (s,z))).comp
        (mfderivWithin 𝓘(ℝ,ℝ) I (fun r => F (r,z)) J.carrier s) : ℝ →L[ℝ] X) J.carrier s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      ((hZ (F (s,z))).hasMFDerivAt.comp_hasMFDerivWithinAt s hd)
  rw [← H.velocity s hs]
  exact hc.hasDerivWithinAt

theorem ball_flow (B : BallSection t Z P u v ρ) (hρ : ContinuousOn ρ (Icc u v))
    (hZ : MDifferentiable I S Z)
    (hL : ∀ s ∈ Icc u v, ∀ x, ‖x‖ < ρ s →
      ‖(mvfderiv I Z (P (s,x)) (normalVelocity I g t (P (s,x))) : X)‖ ≤ L)
    {s₀ s₁ : J} (hs₀ : s₀.val ∈ Icc u v) (hs₁ : s₁.val ∈ Icc u v)
    (x₀ : Metric.ball (0:X) (ρ s₀.val))
    (hm : ∀ s ∈ uIcc s₀.val s₁.val, ‖x₀.val‖ + L*|s-s₀.val| < ρ s)
    (s : J) (hs : s.val ∈ uIcc s₀.val s₁.val) :
    let q := h.leafFlow s₀ s (B.atTime s₀ hs₀ x₀)
    q ∈ B.cut s (uIcc_subset_Icc hs₀ hs₁ hs) ∧
      ‖Z q.val - x₀.val‖ ≤ L*|s.val-s₀.val| := by
  intro q
  let p := B.atTime s₀ hs₀ x₀
  let z := (h.slice s₀).symm p
  let Q := fun r => F (r,z)
  have h₀ : Q s₀.val = P (s₀.val,x₀.val) :=
    congrArg Subtype.val (h.leafFlow_self s₀ p)
  have hi : uIcc s₀.val s.val ⊆ uIcc s₀.val s₁.val := uIcc_subset_uIcc left_mem_uIcc hs
  have hJ : uIcc s₀.val s.val ⊆ J.carrier := J.connected.uIcc_subset s₀.property s.property
  have hsub := hi.trans (uIcc_subset_Icc hs₀ hs₁)
  have H := B.trajectory hs₀ (hsub right_mem_uIcc)
    (show ‖x₀.val‖ < ρ s₀.val by simpa only [Metric.mem_ball,dist_zero_right] using x₀.property) hρ
    ((h.param.orbit z).path.continuousOn.mono hJ)
    (fun r hr => h.param.level _ (hJ hr) z) h₀
    (fun _ hr => (h.coordinate_velocity hZ z (hJ hr)).mono hJ)
    (fun r hr hx he => by
      have K := hL r (hsub hr) _ hx
      rw [he] at K
      exact K)
    (fun r hr => hm r (hi hr))
  exact ⟨(B.mem_cut _ _ _).mpr ⟨H.1,H.2.1⟩,H.2.2⟩

theorem ball_flow_forward {R C : ℝ} (B : BallSection t Z P u v (fun s => R+C*s))
    (hZ : MDifferentiable I S Z)
    (hL : ∀ s ∈ Icc u v, ∀ x, ‖x‖ < R+C*s →
      ‖(mvfderiv I Z (P (s,x)) (normalVelocity I g t (P (s,x))) : X)‖ ≤ L)
    (hC : L ≤ C) {s₀ s₁ : J} (hs₀ : s₀.val ∈ Icc u v) (hs₁ : s₁.val ∈ Icc u v)
    (hle : s₀ ≤ s₁) :
    MapsTo (h.leafFlow s₀ s₁) (B.cut s₀ hs₀) (B.cut s₁ hs₁) := by
  rintro _ ⟨x,rfl⟩
  have hm (r) (hr : r ∈ uIcc s₀.val s₁.val) : ‖x.val‖ + L*|r-s₀.val| < R+C*r := by
    have hx : ‖x.val‖ < R+C*s₀.val := by simpa only [Metric.mem_ball,dist_zero_right] using x.property
    rw [uIcc_of_le (show s₀.val ≤ s₁.val from hle)] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hr.1)]
  exact (h.ball_flow B (by fun_prop) hZ hL hs₀ hs₁ x hm s₁ right_mem_uIcc).1

end Curvature.Registration.Physical
