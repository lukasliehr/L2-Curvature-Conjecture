import Curvature.Geometry.SlabMetric.Space
import Curvature.Optical.SignedFaces.Interior
import Curvature.Optical.SignedPhase.Sign
import Curvature.Strategy.Bootstrap.Phases

/-!
# Signed optical phases on a uniform normal product

Definition `st:fd149-2:faces` and the first part of `st:fd149-2:chart`. The phases `u_σ` of both
signs are smooth up to the caps. The function `U = σu_σ` has the null lapse `b = |∇U|⁻¹` and the
spatial normal `V = b∇U`, whose generator `L = T + V` is the one of `u_σ`. The optical maps of U
are diffeomorphisms of the slices, and b, its angular derivative and the angular Gram form of V are
bounded with the comparison number 2. Then U and `u_σ` are fixed signed phases on `[0,S]`.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open Angular (Space Sphere planeAt)
open Dispersive (angularD Target)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

/-- **Definition `st:fd149-2:faces`.** Phases of both signs on a uniform normal product. The
condition `Tu_σ = -σ|∇u_σ|` with nonvanishing slice gradient is the one of `Strichartz.Phase`, by
`Strichartz.Phase.equation` and `Strichartz.Phase.of_equation`. The fields b and V of `U = σu_σ`
are the functions `Phase.b` and `Phase.N` of the product of `u_σ` with its sign, and the angular
derivative of V is taken in the fixed tangent space. -/
structure SignedFaces {S Λ : ℝ} (D : UniformProduct S Λ) where
  u : Sign → (D.times × Space) × Sphere → ℝ
  phase : ∀ σ : Sign, Strichartz.Phase A D.field (cutClock D.times) σ.val (u σ)
  charts : ∀ (σ : Sign) (r : D.times) (θ : Sphere),
    ∃ e : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Target θ)⟯ Target θ,
      ⇑e = opticalMap (P := fun _ => Space) slice (fun w => σ.val * u σ w) r θ
  null_lapse : ∀ (σ : Sign) p θ, ((phase σ).smul σ.property).b p θ ∈ Icc (1/2 : ℝ) 2
  angular : ∀ (σ : Sign) p θ, ‖angularD (((phase σ).smul σ.property).b p) θ‖ ≤ 2
  gram : ∀ (σ : Sign) p θ (ζ : planeAt θ),
    1/2 * ‖ζ‖^2 ≤ D.field p (angularD (F := Event) (((phase σ).smul σ.property).N p) θ ζ)
        (angularD (F := Event) (((phase σ).smul σ.property).N p) θ ζ) ∧
      D.field p (angularD (F := Event) (((phase σ).smul σ.property).N p) θ ζ)
        (angularD (F := Event) (((phase σ).smul σ.property).N p) θ ζ) ≤ 2 * ‖ζ‖^2

theorem sign_square (σ : Sign) : σ.val * σ.val = 1 := by
  rcases σ.property with h | h <;> rw [h] <;> norm_num

namespace SignedFaces

variable {S Λ : ℝ} {D : UniformProduct S Λ}

/-- The time zero in `[0,S]`. -/
def start (D : UniformProduct S Λ) : D.times := ⟨0,le_rfl,D.length.le⟩

/-- The product as a time slab of the dispersive setting. -/
theorem time_slab (D : UniformProduct S Λ) :
    Dispersive.TimeSlab (V := Space) A D.field D.times (cutClock D.times) (fun _ => Space) slice
      D.slabMetric.temporal.orientation where
  toTemporalSlab := D.temporal
  atlas := transitions
  smooth_clock := cut_clock
  onto := by
    ext r
    exact ⟨by rintro ⟨q,rfl⟩; exact q.1.property,fun hr => ⟨(⟨r,hr⟩,0),rfl⟩⟩
  past := D.slabMetric.temporal.negative_gradient_future

variable (W : SignedFaces D) (σ : Sign)

/-- The function `U = σu_σ`. -/
def U (w : (D.times × Space) × Sphere) : ℝ := σ.val * W.u σ w

/-- The function U is a phase of sign one. -/
theorem U_phase : Strichartz.Phase A D.field (cutClock D.times) 1 (W.U σ) := by
  have h := (W.phase σ).smul σ.property
  rwa [sign_square] at h

/-- The null lapse of `u_σ` and of U. -/
theorem U_b (p : D.times × Space) : (W.U_phase σ).b p = (W.phase σ).b p :=
  (W.phase σ).smul_b σ.property p

/-- The normal is `V = σ b∇u_σ`. -/
theorem U_N (p : D.times × Space) (θ : Sphere) :
    (W.U_phase σ).N p θ = σ.val • (W.phase σ).N p θ :=
  (W.phase σ).smul_N σ.property p θ

/-- The generator is `L = T + V`. -/
theorem U_L (p : D.times × Space) (θ : Sphere) : (W.phase σ).ell p θ =
    normal A D.field (cutClock D.times) p + (W.U_phase σ).N p θ := by
  rw [Strichartz.Phase.ell,W.U_N]

/-- The function U is a fixed signed phase of sign one with the comparison number 2. -/
theorem positive : FixedPhase (V := Space) A D.field D.times (cutClock D.times)
    (fun _ => Space) slice D.slabMetric.temporal.orientation
    (SlabMetric.points (start D)) 1 (W.U σ) 0 S 2 where
  slab := time_slab D
  lt := D.length
  short := by linarith [D.time]
  interval := rfl
  lapse_mem p := by
    rw [D.lapse_eq]
    exact D.lapse _ (incl_mem p)
  product := D.slabMetric.label_product (start D)
  phase := W.U_phase σ
  charts := W.charts σ
  one_le := one_le_two
  null_lapse p θ := by
    have h := W.null_lapse σ p θ
    rwa [one_div] at h
  angular p θ := W.angular σ p θ
  gram p θ ζ := by
    have h := W.gram σ p θ ζ
    rwa [one_div] at h

/-- The function `u_σ` is a fixed signed phase of sign σ with the comparison number 2. -/
theorem fixed : FixedPhase (V := Space) A D.field D.times (cutClock D.times)
    (fun _ => Space) slice D.slabMetric.temporal.orientation
    (SlabMetric.points (start D)) σ.val (W.u σ) 0 S 2 := by
  have h := (W.positive σ).smul σ.property
  have he : (fun w => σ.val * W.U σ w) = W.u σ := funext fun w => by
    rw [U,← mul_assoc,sign_square,one_mul]
  rwa [he,mul_one] at h

end SignedFaces

end Curvature.Optical
