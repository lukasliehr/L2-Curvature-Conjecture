import Curvature.ProductSlab.Cut
import Curvature.ProductSlab.FaceFrame

/-!
# Norms of a compactly differentiated scalar

Definition `st:fd156-1:norms`. The scalar is real or complex, smooth up to the caps, and its full
differential has compact support in the closed cut (`Tests`). The norms are extended nonnegative
numbers. The suprema run over the slices and the faces of the cut. For real scalars the Hermitian
lengths reduce to the real ones.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq differentialSupport)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {𝕜 : Type*} [RCLike 𝕜]

namespace Framed

variable (D : Framed S) (W : Window S) (φ : W.J × Space → 𝕜)

/-- The slice norm `‖dφ(t)‖₂`. -/
def gradNorm (t : W.J) : ℝ≥0∞ := D.norm W 2 (herm (gradLen (D.setting W)) φ) t

/-- The slice norm `‖dTφ(t)‖₂`. -/
def gradTimeNorm (t : W.J) : ℝ≥0∞ :=
  D.norm W 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).T f)) φ) t

/-- The slice norm `‖∇²v‖₂` of the Hessian of `v = φ(t)` for the metric of the slice. -/
def hessNorm (t : W.J) : ℝ≥0∞ := D.norm W 2 (herm (hessLen (D.setting W)) φ) t

/-- The slice norm `‖d²φ(t)‖₂` of the array `(e_i(e_jφ))`. -/
def secondNorm (t : W.J) : ℝ≥0∞ := D.norm W 2 (herm (secondLen (D.setting W)) φ) t

/-- The initial norm `D₂ = ‖∇²v‖₂ + ‖dw‖₂` with `v = φ(s)` and `w = Tφ(s)`. -/
def D₂ (s : W.J) : ℝ≥0∞ := D.hessNorm W φ s + D.gradTimeNorm W φ s

/-- The initial norm `Z₀ = ‖dv‖₂`. -/
def Z₀ (s : W.J) : ℝ≥0∞ := D.gradNorm W φ s

/-- The forcing norm `J_F = ‖d□φ‖_{L²(dV)}`. -/
def JF : ℝ≥0∞ :=
  D.total W 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) φ)

/-- The norm `Z = sup_t ‖dφ(t)‖₂`. -/
def Z : ℝ≥0∞ := ⨆ t, D.gradNorm W φ t

end Framed

/-- The face norms `‖∇_P dφ‖_{L²(H)} + ‖ℓ(dφ)‖_{L²(H)}`. -/
def Face.derivNorm {D : Data S} {W : Window S} (H : Face D W) (φ : W.J × Space → 𝕜) : ℝ≥0∞ :=
  H.norm 2 (herm H.screenArray φ) + H.norm 2 (herm H.rayArray φ)

/-- The norm `Y`, the supremum of the slice norms of `d²φ` and `dTφ` plus the supremum of the face
norms of `∇_P dφ` and `ℓ(dφ)`. -/
def Data.Y (D : Data S) (W : Window S) (φ : W.J × Space → 𝕜) : ℝ≥0∞ :=
  (⨆ t, D.secondNorm W φ t + D.gradTimeNorm W φ t) + ⨆ H : Face D W, H.derivNorm φ

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem constant_support (c : ℝ) (p : M) : p ∉ differentialSupport I (fun _ : M => c) := by
  have h : {p : M | mvfderiv I (fun _ : M => c) p ≠ 0} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp (by rw [mvfderiv_const])
  rw [differentialSupport,h,closure_empty]
  exact notMem_empty p

variable {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t) (φ : M → ℝ)

theorem herm_gradLen_real : herm (gradLen C) φ = gradLen C φ :=
  herm_real (fun p => gradLen_zero C (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

theorem herm_gradT_real : herm (fun f => gradLen C (C.T f)) φ = gradLen C (C.T φ) :=
  herm_real (a := fun f => gradLen C (C.T f))
    (fun p => gradLen_T_zero C (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

theorem herm_secondLen_real : herm (secondLen C) φ = secondLen C φ :=
  herm_real (fun p => secondLen_zero C (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

theorem herm_hessLen_real : herm (hessLen C) φ = hessLen C φ :=
  herm_real (fun p => hessLen_zero C (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

theorem box_constant (c : ℝ) : C.box (fun _ => c) = fun _ => 0 := by
  funext p
  exact image_eq_zero_of_notMem_tsupport fun h =>
    constant_support c p ((Atoms.box_support C (test_const c)).1 h)

theorem herm_gradBox_real : herm (fun f => gradLen C (C.box f)) φ = gradLen C (C.box φ) :=
  herm_real (a := fun f => gradLen C (C.box f)) (fun p => by
    rw [box_constant C 0]
    exact gradLen_zero C (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

end Real

theorem Face.herm_screen_real {D : Data S} {W : Window S} (H : Face D W) (φ : W.J × Space → ℝ) :
    herm H.screenArray φ = H.screenArray φ :=
  herm_real (fun p => H.screenArray_zero (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

theorem Face.herm_ray_real {D : Data S} {W : Window S} (H : Face D W) (φ : W.J × Space → ℝ) :
    herm H.rayArray φ = H.rayArray φ :=
  herm_real (fun p => H.rayArray_zero (constant_support 0 p)) (fun _ _ => Real.sqrt_nonneg _) φ

end Curvature.ProductSlab
