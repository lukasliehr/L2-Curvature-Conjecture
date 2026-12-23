import Curvature.Aggregation.CompactEstimates.MeasurePairing
import Curvature.Aggregation.CompactNormal.RoughRows

/-!
# The slots of the spatial current

For Lemma `st:fd140-2:compact-estimates`. For a jointly smooth scalar `A` on the cylinder of the
cutoff the slots are the components of the spatial tensors `∇A`, `ΘA` and `αA` in a Borel frame of
the slices, with `Θ(Y,Z) = g(∇_{ΠY}N,ΠZ)` and `α = ∇_NN`. The values of these tensors on constant
vectors are jointly smooth. Hence the arrays are jointly Borel, bounded, and zero off the cylinder.
If `A` vanishes off a closed interval of the labels, this holds for the arrays, too. The lengths are
`|∇A|`, `|Θ||A|` and `|α||A|`, with `|Θ| ≤ |χ|+|k|`.
-/

open Filter Set MeasureTheory Module
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Aggregation.CompactEstimates

open Angular (Space Sphere)
open CapInputs
open CapTransfer (complexify complexify_length components components_norm gradient_pair)
open CompactNormal (CylinderScalar cylinder_diff label_diff)
open Dispersive.Rays (joint_chi joint_const joint_diff joint_eval joint_zeta)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (Theta alpha alpha_pair len len_frame len_lower len_nonneg theta_split)
open Optical.NormalData (Event)
open TransportCap (SliceFrame joint_borel)

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-! ### Tensors on the cylinder of the cutoff -/

/-- A covariant tensor of the slices with an angle, whose values on constant vectors are jointly
smooth, and which vanishes off the cylinder of the cutoff. -/
structure CylinderTensor (P : GeometryPair κ G) {r : ℕ}
    (T : Event → Sphere → Space [×r]→L[ℝ] ℝ) : Prop where
  joint : ∀ v : Fin r → Space, ∃ f : Event → Sphere → ℝ, G.phase.JointFunction f ∧
    ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, T q θ v = f q θ
  off : ∀ q : Event, q.1 ∈ Icc 0 S → q.2 ∉ P.ball → ∀ θ, T q θ = 0

/-- The components of a real tensor in a frame of the slices. -/
def realArray (e : SliceFrame G.slab) {r : ℕ} (T : Event → Sphere → Space [×r]→L[ℝ] ℝ) (q : Event)
    (θ : Sphere) : Slots r := components e q (complexify (T q θ))

theorem realArray_apply (e : SliceFrame G.slab) {r : ℕ} (T : Event → Sphere → Space [×r]→L[ℝ] ℝ)
    (q : Event) (θ : Sphere) (I : Fin r → Fin 3) :
    realArray e T q θ I = ((T q θ fun i => e.basis q (I i) : ℝ) : ℂ) := rfl

section Tensors

variable (e : SliceFrame G.slab) {r : ℕ} {T : Event → Sphere → Space [×r]→L[ℝ] ℝ}

theorem realArray_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    ‖realArray e T q θ‖ = len G.slab q (T q θ) :=
  (components_norm hq _).trans (complexify_length q hq _)

variable {P : GeometryPair κ G} (h : CylinderTensor P T)
include h

theorem realArray_borel : JointBorel S (realArray e T) :=
  (G.components_borel e (T := fun q θ =>
    (T q θ).compContinuousLinearMap fun _ => .snd ℝ ℝ Space) fun v => by
      obtain ⟨f,hf,h'⟩ := h.joint v
      exact JointBorel.congr (joint_borel hf) fun q hq θ => h' q hq θ).congr fun _ _ _ => rfl

omit e in
theorem tensor_bounded : ∃ M : ℝ≥0, ∀ (e : SliceFrame G.slab) (q : Event), q.1 ∈ Icc 0 S → ∀ θ,
    ‖realArray e T q θ‖ₑ ≤ P.ball.indicator (fun _ => (M : ℝ≥0∞)) q.2 := by
  obtain ⟨M,hM⟩ := G.length_bounded P.ball_compact (T := T) fun v => by
    obtain ⟨f,hf,h'⟩ := h.joint v
    exact (PhaseSlab.joint_continuousOn hf).congr fun z hz => h' z.1 hz.1.1 z.2
  refine ⟨M,fun e q hq θ => ?_⟩
  by_cases hq' : q.2 ∈ P.ball
  · rw [indicator_of_mem hq',← ofReal_norm,realArray_norm e hq,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hM q hq hq' θ)
  · have h₀ : realArray e T q θ = 0 := by
      ext I
      rw [realArray_apply,h.off q hq hq' θ]
      exact Complex.ofReal_zero
    rw [h₀,enorm_zero]
    exact zero_le

end Tensors

/-! ### The three tensors -/

/-- The covector `∇A` of the slices. -/
def slopeTensor (G : ChartedSlab S Kg) (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) :
    Space [×1]→L[ℝ] ℝ :=
  one ((diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => A p θ) q :
    ℝ × Space →L[ℝ] ℝ).comp (.inr ℝ ℝ Space))

/-- The tensor `ΘA`. -/
def shearTensor (G : ChartedSlab S Kg) (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) :
    Space [×2]→L[ℝ] ℝ := A q θ • two (Theta G.phase q θ)

/-- The covector `αA`. -/
def turnTensor (G : ChartedSlab S Kg) (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) :
    Space [×1]→L[ℝ] ℝ := A q θ • one (G.slab.slice q (alpha G.phase q θ))

theorem slopeTensor_apply (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) (v : Fin 1 → Space) :
    slopeTensor G A q θ v = diff (E := Space) (Time.Domain.closedInterval G.pos)
      (fun p => A p θ) q ((0:ℝ),v 0) := rfl

theorem shearTensor_apply (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) (v : Fin 2 → Space) :
    shearTensor G A q θ v = A q θ * Theta G.phase q θ (v 0) (v 1) := rfl

theorem turnTensor_apply (A : Event → Sphere → ℝ) (q : Event) (θ : Sphere) (v : Fin 1 → Space) :
    turnTensor G A q θ v = A q θ * G.slab.slice q (alpha G.phase q θ) (v 0) := rfl

section Cylinder

variable {P : GeometryPair κ G} {A : Event → Sphere → ℝ} (h : CylinderScalar P A)
include h

theorem slope_cylinder : CylinderTensor P (slopeTensor G A) where
  joint v := ⟨_,joint_diff h.joint (joint_const (v 0)),fun _ _ _ => rfl⟩
  off _ hq hq' θ := ContinuousMultilinearMap.ext fun _ => cylinder_diff h hq hq' θ _

theorem shear_cylinder : CylinderTensor P (shearTensor G A) where
  joint v := by
    have h₁ := joint_eval (P := G.phase) joint_chi fun i => joint_const (v i)
    have h₂ := joint_eval (P := G.phase) (T := fun q θ => two (G.phase.jet q θ).eta)
      (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_eta hψ hθ⟩) fun i => joint_const (v i)
    refine ⟨fun q θ => A q θ * (two (G.phase.jet q θ).chi (fun i => ((0:ℝ),v i)) +
      two (G.phase.jet q θ).eta fun i => ((0:ℝ),v i)),fun χ hχ ψ hψ =>
        (h.joint χ hχ ψ hψ).mul ((h₁ χ hχ ψ hψ).add (h₂ χ hχ ψ hψ)),fun q hq θ => ?_⟩
    have hp (W : Space) : (G.phase.jet q θ).proj ((0:ℝ),W) =
      ((0:ℝ),PhaseSlab.projN G.phase q θ W) := PhaseSlab.proj_slice G.phase W
    rw [shearTensor_apply,theta_split G.phase hq (mem_univ θ)]
    change _ = A q θ * ((G.phase.jet q θ).chi (0,v 0) (0,v 1) +
      (G.phase.jet q θ).eta (0,v 0) (0,v 1))
    rw [Jet.eta_apply,hp,hp]
    rfl
  off q hq hq' θ := by rw [shearTensor,h.off q hq hq' θ,zero_smul]

theorem turn_cylinder : CylinderTensor P (turnTensor G A) where
  joint v := by
    have h₁ := joint_eval (P := G.phase) (T := fun q θ => one (G.phase.jet q θ).kappa)
      (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_kappa hψ hθ⟩) fun i => joint_const (v i)
    have h₂ := joint_eval (P := G.phase) joint_zeta fun i => joint_const (v i)
    refine ⟨fun q θ => A q θ * (one (G.phase.jet q θ).kappa (fun i => ((0:ℝ),v i)) -
      one (G.phase.jet q θ).zeta fun i => ((0:ℝ),v i)),fun χ hχ ψ hψ =>
        (h.joint χ hχ ψ hψ).mul ((h₁ χ hχ ψ hψ).sub (h₂ χ hχ ψ hψ)),fun q hq θ => ?_⟩
    rw [turnTensor_apply,alpha_pair G.phase θ hq]
    refine congrArg (fun a => A q θ * (a - Canonical.zeta G.phase q θ (v 0))) ?_
    change _ = (G.phase.jet q θ).k (G.phase.N q θ) (G.phase.proj q θ (0,v 0))
    rw [PhaseSlab.proj_slice]
    rfl
  off q hq hq' θ := by rw [turnTensor,h.off q hq hq' θ,zero_smul]

end Cylinder

/-! ### The supports in the labels -/

section Labels

variable {A : Event → Sphere → ℝ} {θ : Sphere} {lo hi : ℝ}
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → G.phase.phase θ q ∉ Icc lo hi → A q θ = 0) {q : Event}
    (hq : q.1 ∈ Icc 0 S) (hθ : G.phase.phase θ q ∉ Icc lo hi)
include h hq hθ

theorem slope_label : slopeTensor G A q θ = 0 :=
  ContinuousMultilinearMap.ext fun _ => label_diff h hq hθ _

theorem shear_label : shearTensor G A q θ = 0 := by rw [shearTensor,h q hq hθ,zero_smul]

theorem turn_label : turnTensor G A q θ = 0 := by rw [turnTensor,h q hq hθ,zero_smul]

end Labels

/-! ### The lengths -/

section Lengths

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem length_scale {n : ℕ} (a : ℝ) (B : Space [×n]→L[ℝ] ℝ) :
    len G.slab q (a • B) = |a| * len G.slab q B := by
  have hb := Canonical.sliceBasis_ortho (D := G.slab) hq
  rw [len_frame (D := G.slab) hq hb,len_frame (D := G.slab) hq hb]
  have h₁ (I : Fin n → Fin 3) : ‖(a • B) fun i => Canonical.sliceBasis G.slab q (I i)‖ ^ 2 =
      |a| ^ 2 * ‖B fun i => Canonical.sliceBasis G.slab q (I i)‖ ^ 2 := by
    rw [_root_.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs a]
  simp only [h₁]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg a)]

/-- `|∇A|`. -/
theorem slope_length {A : Event → Sphere → ℝ} (hA : G.phase.JointFunction A) (θ : Sphere) :
    len G.slab q (slopeTensor G A q θ) = G.gradient (fun p => A p θ) q := by
  refine Eq.trans (congrArg (len G.slab q) (ContinuousMultilinearMap.ext fun v => ?_))
    (len_lower (D := G.slab) hq _)
  exact (gradient_pair hq (Buffer.function_of_contDiff
    (OrientedGram.joint_smooth hA θ)) (v 0)).symm

theorem shear_length (A : Event → Sphere → ℝ) (θ : Sphere) :
    len G.slab q (shearTensor G A q θ) = |A q θ| * len G.slab q (two (Theta G.phase q θ)) :=
  length_scale hq _ _

/-- `|αA| = |α||A|`. -/
theorem turn_length (A : Event → Sphere → ℝ) (θ : Sphere) :
    len G.slab q (turnTensor G A q θ) = |A q θ| * G.size .alpha q θ :=
  length_scale hq _ _

end Lengths

end Curvature.Aggregation.CompactEstimates
