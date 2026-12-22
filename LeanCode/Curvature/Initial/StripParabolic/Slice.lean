import Curvature.Initial.StripParabolic.Control

/-!
# The perturbation of the planar heat equation on a slice

The time variation of the volume density never enters. At each
order multiply the gradient at the next higher order, then take
the distributional divergence. The same estimates include the
endpoint pairings against compact tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


/-- The entries here are a, a⁻¹, ρ, 1−ρ, V and ργ⁻¹−I. -/
structure Slice where
  a : Scalar
  inverse : Scalar
  rho : Scalar
  error : Scalar
  V : Fin 2 → Scalar
  J : Fin 2 → Fin 2 → Scalar

namespace Slice
variable (S : Slice)

def drift (p : Scalar) := ∑ i, S.V i * part i p
def flux (p : Scalar) (i : Fin 2) := ∑ j, S.J i j * part j p
def divergence (p : Scalar) := ∑ i, part i (S.flux p i)
def residual (p q h : Scalar) := S.rho * (S.a * h) + S.error * q + S.rho * S.drift p + S.divergence p

structure Bounds (M δ : ℝ) : Prop where
  one : 1 ≤ M
  nonneg : 0 ≤ δ
  lapse : Multiplies S.a M
  inverse : Multiplies S.inverse M
  density : Multiplies S.rho M
  time : Multiplies S.error (M*δ)
  horizontal : ∀ i, Multiplies (S.V i) (M*δ)
  matrix : ∀ i j, Multiplies (S.J i j) (M*δ)
  regular : ∀ i j, ContDiff ℝ ∞ (S.J i j)

variable {S} {M δ b P Q H : ℝ} {p q h : Scalar}
    (B : S.Bounds M δ) (hb : |b| ≤ 3/2) (hb' : |b+1| ≤ 3/2)
    (hp : Controlled (b+2) P p) (sp : ContDiff ℝ ∞ p)

namespace Bounds
include B hb' hp sp

theorem drift : Controlled b (2*(M*δ*P)) (S.drift p) := by
  apply Controlled.pair
  intro i
  exact ((B.horizontal i).2 hb' (hp.derivative sp i (by ring))).lower (by linarith)

theorem flux (i : Fin 2) : Controlled (b+1) (2*(M*δ*P)) (S.flux p i) := by
  apply Controlled.pair
  intro j
  exact (B.matrix i j).2 hb' (hp.derivative sp j (by ring))

theorem divergence : Controlled b (2*(2*(M*δ*P))) (S.divergence p) := by
  apply Controlled.pair
  intro i
  have hs : ContDiff ℝ ∞ (S.flux p i) := by
    rw [Slice.flux,Fin.sum_univ_two]
    exact ((B.regular i 0).mul (BranchProducts.part_smooth 0 sp)).add
      ((B.regular i 1).mul (BranchProducts.part_smooth 1 sp))
  exact (B.flux hb' hp sp i).derivative hs i (by ring)

include hb

theorem residual (hq : Controlled b Q q) (hh : Controlled b H h) :
    Controlled b (M^2 * H + (8*M^2*δ) * (P+Q)) (S.residual p q h) := by
  have ht := B.time.2 hb hq
  have ha := B.density.2 hb (B.lapse.2 hb hh)
  have hd := B.density.2 hb (B.drift hb' hp sp)
  refine (((ha.add ht).add hd).add (B.divergence hb' hp sp)).enlarge ?_
  have hM : M ≤ M^2 := by nlinarith [B.one]
  have hδ := B.nonneg
  have ht' := mul_le_mul_of_nonneg_right hM (mul_nonneg hδ hq.nonneg)
  have hd' := mul_le_mul_of_nonneg_right hM (mul_nonneg hδ hp.nonneg)
  linarith only [ht',hd',mul_nonneg (sq_nonneg M) (mul_nonneg hδ hq.nonneg),
    mul_nonneg (sq_nonneg M) (mul_nonneg hδ hp.nonneg)]

theorem normal (hq : Controlled b Q q) :
    Controlled b (M*(Q + 2*(M*δ*P))) (S.inverse * (q - S.drift p)) :=
  B.inverse.2 hb (hq.sub (B.drift hb' hp sp))

end Bounds

theorem endpoint (B : S.Bounds M δ)
    (hp : Controlled (1/2) P p) (hq : Controlled (-3/2) Q q) (sp : ContDiff ℝ ∞ p)
    (φ : Core) :
    ‖∫ y, φ y * (S.error y * q y)‖ ≤ M*δ*Q * ‖testMap (3/2) φ‖ ∧
    ‖∫ y, φ y * S.divergence p y‖ ≤ 4*M*δ*P * ‖testMap (3/2) φ‖ := by
  have he : Controlled ((-3/2)+2) P p := by rw [show (-3/2:ℝ)+2 = 1/2 by ring]; exact hp
  have ht := (B.time.2 (by norm_num : |(-3/2:ℝ)| ≤ 3/2) hq).test φ
  have hd := (B.divergence (b := -3/2) (by norm_num) he sp).test φ
  rw [show -(-3/2:ℝ) = 3/2 by ring] at ht hd
  rw [show 4*M*δ*P = 2*(2*(M*δ*P)) by ring]
  exact ⟨ht,hd⟩

end Slice

end Curvature.Initial.StripParabolic
