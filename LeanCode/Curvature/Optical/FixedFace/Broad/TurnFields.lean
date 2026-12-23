import Curvature.Optical.FixedFace.Broad.DirectionFacts
import Curvature.Optical.FixedFace.Ordinary.Scalars

/-!
# The angular derivatives as fields on the face

For `st:first-angular:broad-transfer:main`. The projected derivatives `C` and `Z` restrict to smooth
tensor fields of the plane energy, and `p` and `p/b` to smooth functions. Their lengths and the
lengths of their derivatives along L are the magnitudes at the points of the face, so the ray
estimates of the plane energy apply. The signed chart bound gives `|W| ≤ √K`.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Angular (Sphere ChartPlane planeAt)
open AngularGeometry (ChartNorm PositivePhase SpherePhase one two)
open AngularGeometry.NormalSlab (diff)
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Dispersive (angularD)
open Sharp.Frame (SlabField Smooth)

/-- A screen tensor is represented by its components on the slices. -/
theorem Charts.Opposite.slices_sliced {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K}
    {P : SpherePhase B.product} {θ : Sphere} (hC : C.Opposite P θ) {r : ℕ}
    {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ} (hF : P.ScreenTensor θ F) :
    C.Slices F (sliced F) := fun q hq w => by
  have h := congrArg (fun G : ChartPoint [×r]→L[ℝ] ℝ => G fun i => (0,w i)) (hF.screen q hq.1)
  refine h.symm.trans (congrArg (F q) (funext fun i => ?_))
  exact hC.proj hq (0,w i)

namespace FaceDirection

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

/-- `|W|² = G(v,v) ≤ K_ch ≤ K`. -/
theorem W_le {q : ChartPoint} (hq : q ∈ Lapse.slab s) : I.length .W q ≤ √K := by
  refine Real.sqrt_le_sqrt ?_
  have hG := ((I.signedChartBounds I.σ q hq I.θ).2.2 I.v).2
  rw [I.unit,one_pow,mul_one] at hG
  have hK : I.Kch ≤ K := by
    have h₁ : I.Kch ≤ I.Kch ^ 6 := le_self_pow₀ I.chart_one (by norm_num)
    have h₂ := zero_le_one.trans I.chart_one
    nlinarith [I.chart_le,pow_nonneg h₂ 6]
  refine le_trans (le_of_eq ?_) (hG.trans hK)
  rw [I.W_eq hq]
  change I.slab.metric q _ _ = _
  rw [Lapse.Fields.metric_apply,mul_zero,zero_add,NormalizedPhase.Product.G]
  change _ = (product I.slab).h q _ _
  rw [product_h]
  rfl

/-- The field `C` on the face. -/
def faceC : SlabField 0 2 := I.coords.faceField I.level (sliced fun q => two (I.C q))

/-- The field `Z` on the face. -/
def faceZ : SlabField 0 1 := I.coords.faceField I.level (sliced fun q => one (I.Z q))

theorem C_tensor : I.wave.ScreenTensor I.θ fun q => two (I.C q) :=
  PhaseFields.dchi_tensor I.wave I.θ I.turn

theorem Z_tensor : I.wave.ScreenTensor I.θ fun q => one (I.Z q) :=
  PhaseFields.dzeta_tensor I.wave I.θ I.turn

theorem faceC_smooth : Smooth s I.faceC :=
  I.coords.faceField_smooth I.level (full I.slab) (sliced_smooth I.C_tensor.smooth)

theorem faceZ_smooth : Smooth s I.faceZ :=
  I.coords.faceField_smooth I.level (full I.slab) (sliced_smooth I.Z_tensor.smooth)

section Point

variable {y : Base} (hy : y ∈ domain s)
include hy

theorem faceC_length : I.leaf.length I.faceC y = I.length .C (I.point y) :=
  (I.opposite.size_face I.level (full I.slab) hy (I.opposite.slices_sliced I.C_tensor)).symm

theorem faceZ_length : I.leaf.length I.faceZ y = I.length .Z (I.point y) :=
  (I.opposite.size_face I.level (full I.slab) hy (I.opposite.slices_sliced I.Z_tensor)).symm

theorem faceC_DL : I.leaf.length (I.leaf.DL I.faceC) y = I.length .LC (I.point y) :=
  (I.opposite.size_DL I.level (full I.slab) hy I.C_tensor (sliced_smooth I.C_tensor.smooth)
    (I.opposite.slices_sliced I.C_tensor)).symm

theorem faceZ_DL : I.leaf.length (I.leaf.DL I.faceZ) y = I.length .LZ (I.point y) :=
  (I.opposite.size_DL I.level (full I.slab) hy I.Z_tensor (sliced_smooth I.Z_tensor.smooth)
    (I.opposite.slices_sliced I.Z_tensor)).symm

end Point

/-! ### The angular lapse -/

/-- The quotient `p/b`, the angular derivative of `log b`. -/
def quotient (q : ChartPoint) : ℝ := I.p q / I.wave.b q I.θ

theorem wave_pos {q : ChartPoint} (hq : q ∈ Lapse.slab s) : 0 < I.wave.b q I.θ :=
  I.wave.b_pos hq.1 (mem_univ I.θ)

theorem quotient_smooth : ContDiffOn ℝ ∞ I.quotient (Lapse.slab s) :=
  I.p_contDiff.div (PhaseFields.b_smooth I.wave I.θ) fun _ hq => (I.wave_pos hq).ne'

/-- `Lb = -bd`. -/
theorem outgoing_b {q : ChartPoint} (hq : q ∈ Lapse.slab s) :
    diff I.slab.times (fun q => I.wave.b q I.θ) q (I.wave.L q I.θ) =
      -(I.wave.b q I.θ * (I.wave.jet q I.θ).d) := by
  have hθ := mem_univ (α := Sphere) I.θ
  rw [PositivePhase.diff_b hq.1 hθ,PositivePhase.L_at hq.1 hθ,PositivePhase.b_at hq.1 hθ,
    PositivePhase.jet_at hq.1 hθ]
  exact AngularGeometry.LocalOptics.transport_b (PositivePhase.mem_point hq.1 hθ)

/-- `L(p/b) = -(ζ+κ̄)(W)`. -/
theorem outgoing_quotient {q : ChartPoint} (hq : q ∈ Lapse.slab s) :
    fderivWithin ℝ I.quotient (Lapse.slab s) q (I.wave.L q I.θ) =
      -((I.wave.jet q I.θ).zeta (I.W q) + (I.wave.jet q I.θ).U (I.W q)) := by
  have hb := (I.wave_pos hq).ne'
  have hd {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab s)) :=
    ((hf q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₁ : fderivWithin ℝ I.p (Lapse.slab s) q (I.wave.L q I.θ) =
      -((I.wave.jet q I.θ).d * I.p q) - I.wave.b q I.θ *
        ((I.wave.jet q I.θ).zeta (I.W q) + (I.wave.jet q I.θ).U (I.W q)) :=
    PositivePhase.transport_bdot hq.1 (mem_univ I.θ) I.turn
  have h₂ := I.outgoing_b hq
  have hm : HasFDerivWithinAt I.p _ (Lapse.slab s) q :=
    ((hd I.quotient_smooth).mul (hd (PhaseFields.b_smooth I.wave I.θ))).congr
      (fun q' hq' => (div_mul_cancel₀ _ (I.wave_pos hq').ne').symm) (div_mul_cancel₀ _ hb).symm
  rw [hm.fderivWithin (I.slab.unique q hq)] at h₁
  change I.quotient q * diff I.slab.times (fun q => I.wave.b q I.θ) q (I.wave.L q I.θ) +
    I.wave.b q I.θ * _ = _ at h₁
  have hq' : I.p q = I.quotient q * I.wave.b q I.θ := (div_mul_cancel₀ _ hb).symm
  rw [h₂,hq'] at h₁
  refine mul_left_cancel₀ hb ?_
  linear_combination h₁

end FaceDirection

end Curvature.Optical.FixedFace
