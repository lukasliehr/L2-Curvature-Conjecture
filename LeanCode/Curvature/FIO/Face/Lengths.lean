import Curvature.FIO.Face.Extension
import Curvature.Optical.Buffer.Angular.OwnBounds
import Curvature.Optical.CapProducts.RayTransport.Amplitudes

/-!
# Continuity of the lengths of optical fields

For `st:fd140-1:shear`, `st:fd140-1:d-gradient`, `st:fd140-1:source-formula` and
`st:p1-source:derivative`. The lengths of screen fields, of slice gradients, of `∇N` and of the
slice derivative of an extended screen tensor are continuous on the closed slab times all angles.
Hence they are jointly Borel there, and measurable on every face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Chart (Form Lin)
open Dispersive.Rays (joint_const joint_diff joint_N)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab gradN secondForm)
open Optical.CapProducts (joint_tensor_on joint_vector_on tensor_continuousOn)
open Optical.FixedFace (turnObserver)

variable {S K : ℝ} (B : BufferSlab S K) {r : ℕ}

set_option quotPrecheck false in
local notation "𝓐" => (Icc (0:ℝ) S ×ˢ (univ : Set Space)) ×ˢ (univ : Set Sphere)

/-- The observer length of a continuous family of tensors. -/
theorem family_size {T : (ℝ × Space) × Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : ContinuousOn T 𝓐) : ContinuousOn (fun z => PhaseSlab.size B.slab z.1 (T z)) 𝓐 :=
  size_continuousOn continuousOn_fst (fun _ hz => hz.1.1) hT

/-- The length of a jointly smooth screen field. -/
theorem screen_size {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : B.phase.ScreenField T) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => B.phase.size z.1 z.2 (T z.1 z.2)) 𝓐 :=
  (family_size B (joint_tensor_on B hT.smooth)).congr fun _ hz =>
    (FixedFace.size_screen hz.1.1 (mem_univ _) (hT.screen _ hz.1.1 _ (mem_univ _))).symm

/-- The covariant derivative of a jointly smooth tensor along a jointly smooth field. -/
private theorem covT_joint {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    {Y : ℝ × Space → Sphere → ℝ × Space} (hT : B.phase.JointTensor T)
    (hY : B.phase.JointVector Y) :
    B.phase.JointTensor fun p θ => B.slab.covT p (fun q => T q θ) (Y p θ) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hT.comp hψ hθ).covT hθ (hY.comp hψ hθ)⟩

private theorem cov_joint {Y Z : ℝ × Space → Sphere → ℝ × Space} (hY : B.phase.JointVector Y)
    (hZ : B.phase.JointVector Z) :
    B.phase.JointVector fun p θ => B.slab.cov p (fun q => Y q θ) (Z p θ) :=
  .of fun _ hψ => ⟨_,fun _ hθ => (hY.comp hψ hθ).cov hθ (hZ.comp hψ hθ)⟩

/-- The length of the slice derivative of an extended tensor. -/
theorem gradExt_size {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : B.phase.JointTensor T) : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      PhaseSlab.size B.slab z.1 (gradExt B.slab (fun q => T q z.2) z.1)) 𝓐 := by
  refine family_size B (tensor_continuousOn fun m => ?_)
  exact (joint_tensor_on B (covT_joint B hT (joint_const (m 0).2))).eval continuousOn_const

theorem slice_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.slice z.1) 𝓐 :=
  ContinuousOn.comp (g := B.slab.slice) (t := Icc 0 S ×ˢ univ)
    (fun _ hp => (B.slab.slice_smoothWithin hp.1).continuousWithinAt) continuousOn_fst
    fun _ hz => hz.1

/-- The length `|∇N|`. -/
theorem turn_size : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    turnObserver B.slab z.1 (gradN B.phase z.2 z.1)) 𝓐 := by
  refine family_size B (tensor_continuousOn fun m => ?_)
  have hv := continuous_snd.comp_continuousOn (joint_vector_on B
    (cov_joint B joint_N (joint_const (m 0).2)))
  refine ((slice_on B).clm_apply hv |>.clm_apply (continuousOn_const (c := (m 1).2))).congr
    fun z hz => ?_
  refine (PhaseSlab.observer_split B.slab hz.1.1 _ _).trans ?_
  change (B.slab.n z.1) ^ 2 * 0 * (m 1).1 + _ = _
  rw [mul_zero,zero_mul,zero_add]
  rfl

/-- The length of a slice gradient is the length of the differential on spatial vectors. -/
theorem grad_length {J : Time.Domain} (D : NormalSlab J Space Space) {f : ℝ × Space → ℝ}
    (hf : SmoothFunction J Space f) {p : ℝ × Space} (hp : p.1 ∈ J.carrier) :
    D.length p (D.grad p f) = PhaseSlab.size D p (one ((diff J f p).comp Buffer.spatial)) := by
  rw [← PhaseSlab.vsize_slice D hp,PhaseSlab.vsize_flat D hp]
  refine congrArg (fun a => PhaseSlab.size D p (one a)) (ContinuousLinearMap.ext fun X => ?_)
  rw [PhaseSlab.observer_split D hp,mul_zero,zero_mul,zero_add]
  exact (D.grad_pair hp _ X.2).trans (PhaseSlab.diff_slice hf hp D X.2).symm

/-- The length of the slice gradient of a jointly smooth function. -/
theorem grad_size {f : ℝ × Space → Sphere → ℝ} (hf : B.phase.JointFunction f) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      B.slab.length z.1 (B.slab.grad z.1 fun q => f q z.2)) 𝓐 := by
  have hv (v : Space) : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      diff (Time.Domain.closedInterval B.pos) (fun q => f q z.2) z.1 ((0:ℝ),v)) 𝓐 :=
    (PhaseSlab.joint_continuousOn (joint_diff hf (joint_const (P := B.phase) v))).mono
      fun z hz => ⟨⟨hz.1.1,mem_univ _⟩,mem_univ _⟩
  have h : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      one ((diff (Time.Domain.closedInterval B.pos) (fun q => f q z.2) z.1).comp
        Buffer.spatial)) 𝓐 := tensor_continuousOn fun m => hv (m 0).2
  exact (family_size B h).congr fun z hz =>
    grad_length B.slab (PhaseSlab.joint_slab hf (mem_univ z.2)) hz.1.1

/-- The absolute value of a jointly smooth function. -/
theorem scalar_size {f : ℝ × Space → Sphere → ℝ} (hf : B.phase.JointFunction f) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => |f z.1 z.2|) 𝓐 :=
  ((PhaseSlab.joint_continuousOn hf).mono
    fun _ hz => ⟨⟨hz.1.1,mem_univ _⟩,mem_univ _⟩).abs

/-- The length `|k|`. -/
theorem second_size : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    PhaseSlab.size B.slab z.1 (two (secondForm B.slab z.1))) 𝓐 := by
  refine family_size B (tensor_continuousOn fun m => ?_)
  have hk : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.k z.1) 𝓐 :=
    ContinuousOn.comp (g := B.slab.k) (t := Icc 0 S ×ˢ univ)
      (Buffer.BufferSlab.second_contDiff B).continuousOn continuousOn_fst fun _ hz => hz.1
  exact (hk.clm_apply (continuousOn_const (c := (m 0).2))).clm_apply
    (continuousOn_const (c := (m 1).2))

section Face
variable {B} {X : Type*} [TopologicalSpace X] {f : (ℝ × Space) × Sphere → X}

/-- The values at one angle. -/
theorem at_angle (hf : ContinuousOn f 𝓐) (θ : Sphere) :
    ContinuousOn (fun p => f (p,θ)) (Icc 0 S ×ˢ univ) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hp => ⟨hp,mem_univ _⟩

/-- A function which is continuous on the closed slab is Borel on every level. -/
theorem level_measurable [MeasurableSpace X] [BorelSpace X] (hf : ContinuousOn f 𝓐)
    (θ : Sphere) (z : ℝ) : Measurable ((levelSet B θ z).restrict fun p => f (p,θ)) :=
  ((at_angle hf θ).mono fun _ hp => ⟨hp.1,mem_univ _⟩).restrict.measurable

/-- A real function which is continuous on the closed slab is measurable on every face. -/
theorem face_strong {f : (ℝ × Space) × Sphere → ℝ} (hf : ContinuousOn f 𝓐) (θ : Sphere) (z : ℝ) :
    AEStronglyMeasurable (fun p => f (p,θ)) (measure B θ z) :=
  Buffer.BufferSlab.face_measurable (B := B) (at_angle hf θ) z

end Face
end Curvature.FIO.Face
