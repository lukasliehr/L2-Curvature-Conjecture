import Curvature.Dispersive.Rays.Regularity
import Curvature.FIO.Face.Basic
import Curvature.Optical.Buffer.Angular.TraceSplit
import Curvature.Optical.Buffer.Frame
import Curvature.TransportCap.Frame.Ortho

/-!
# Regularity of the fields of an optical face

For `st:fd140-1:shear`, `st:fd140-1:normal-d` and `st:fd140-1:d-gradient`. The Gram--Schmidt
process for the constant frame gives a smooth orthonormal slice frame on every slab over `ℝ³`.
Hence the observer lengths of continuous tensor fields are continuous up to the caps, also when the
fields depend on a parameter, for example on the angle. Identities between continuous fields extend
from the open slab to both caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Chart (Form Lin)
open Dispersive.Rays
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab SliceFrame function_contDiff metric_contDiff tensor_contDiff
  vector_contDiff vector_of_contDiff)
open Slab (side)
open TransportCap (Ortho.first Ortho.second₀ Ortho.second Ortho.third₀ Ortho.third Ortho.triple
  Ortho.unit)

/-! ### Smooth frames -/

section Frame
variable {J : Time.Domain} (D : NormalSlab J Space Space)

private theorem unit_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {A : X → Form Space} {f : X → Space} (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ x ∈ U, 0 < A x (f x) (f x)) : ContDiffOn ℝ ∞ (fun x => Ortho.unit (A x) (f x)) U :=
  ((((hA.clm_apply hf).clm_apply hf).sqrt fun x hx => (h x hx).ne').inv
    fun x hx => (Real.sqrt_pos.mpr (h x hx)).ne').smul hf

/-- Every slab over `ℝ³` has a smooth orthonormal frame of the slices, up to the caps. -/
theorem exists_sliceFrame : Nonempty (SliceFrame D) := by
  let b : Basis (Fin 3) ℝ Space := finBasisOfFinrankEq ℝ Space (by simp)
  have hD : ContDiffOn ℝ ∞ D.slice (side J.carrier Space) := fun p hp => D.slice_smoothWithin hp.1
  have hq (p : ℝ × Space) (hp : p ∈ side J.carrier Space) (v : Space) (hv : v ≠ 0) :
      0 < D.slice p v v := PhaseSlab.slice_pos D hp.1 hv
  have hc (v : Space) : ContDiffOn ℝ ∞ (fun _ : ℝ × Space => v) (side J.carrier Space) :=
    contDiffOn_const
  have h₁ : ContDiffOn ℝ ∞ (fun p => Ortho.first b (D.slice p)) (side J.carrier Space) :=
    unit_contDiffOn hD (hc _) fun p hp => hq p hp _ (b.ne_zero 0)
  have h₂ : ContDiffOn ℝ ∞ (fun p => Ortho.second b (D.slice p)) (side J.carrier Space) :=
    unit_contDiffOn hD ((hc _).sub (((hD.clm_apply (hc _)).clm_apply h₁).smul h₁))
      fun p hp => hq p hp _ (TransportCap.Ortho.second_ne b)
  have h₃ : ContDiffOn ℝ ∞ (fun p => Ortho.third b (D.slice p)) (side J.carrier Space) :=
    unit_contDiffOn hD (((hc _).sub (((hD.clm_apply (hc _)).clm_apply h₁).smul h₁)).sub
      (((hD.clm_apply (hc _)).clm_apply h₂).smul h₂))
      fun p hp => hq p hp _ (TransportCap.Ortho.third_ne b)
  refine ⟨⟨fun i p => Ortho.triple b (D.slice p) i,fun i =>
    vector_of_contDiff (contDiffOn_const.prodMk ?_),fun p hp i j =>
      TransportCap.Ortho.triple_ortho b (PhaseSlab.slice_symm D hp)
        (fun v hv => PhaseSlab.slice_pos D hp hv) i j⟩⟩
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

variable {D} {r : ℕ}

/-- The observer length in a slice frame with the time normal. -/
theorem size_vec (F : SliceFrame D) {p : ℝ × Space} (hp : p.1 ∈ J.carrier)
    (T : (ℝ × Space) [×r]→L[ℝ] ℝ) :
    PhaseSlab.size D p T = √(∑ I : Fin r → Fin 4, (T fun i => F.vec (I i) p) ^ 2) := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  obtain ⟨b,h0,hs,hb⟩ := PhaseSlab.adapted_frame D hp ho
  have h1 : (fun i => F.vec i p) = b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h0.symm
    · rw [hs i,hc i]
      rfl
  rw [← Real.sqrt_sq (PhaseSlab.size_nonneg D _),PhaseSlab.size_sq D hp hb]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (fun e : Fin 4 → ℝ × Space => (T fun i => e (I i)) ^ 2) h1.symm

/-- The observer length of a continuous tensor field is continuous up to the caps. The point of the
slab and the tensor may depend on a parameter. -/
theorem size_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X} {π : X → ℝ × Space}
    (hπ : ContinuousOn π U) (hm : ∀ x ∈ U, (π x).1 ∈ J.carrier)
    {T : X → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : ContinuousOn T U) :
    ContinuousOn (fun x => PhaseSlab.size D (π x) (T x)) U := by
  obtain ⟨F⟩ := exists_sliceFrame D
  have hF (i : Fin 4) : ContinuousOn (fun x => F.vec i (π x)) U :=
    (vector_contDiff (F.vec_smooth i)).continuousOn.comp hπ fun x hx => ⟨hm x hx,mem_univ _⟩
  have h : ContinuousOn (fun x => √(∑ I : Fin r → Fin 4,
      (T x fun i => F.vec (I i) (π x)) ^ 2)) U :=
    (continuousOn_finsetSum _ fun I _ =>
      (hT.eval (continuousOn_pi.mpr fun i => hF (I i))).pow 2).sqrt
  exact h.congr fun x hx => size_vec F (hm x hx) _

end Frame

/-! ### The caps -/

/-- An identity between continuous functions extends from the open slab to both caps. -/
theorem eq_on_caps {S : ℝ} (hS : 0 < S) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ × Space → Y} (hf : ContinuousOn f (Icc 0 S ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 S ×ˢ univ)) (h : ∀ p : ℝ × Space, p.1 ∈ Ioo 0 S → f p = g p)
    {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) : f p = g p := by
  have hs : Icc 0 S ×ˢ (univ : Set Space) ⊆ closure (Ioo 0 S ×ˢ univ) := by
    rw [closure_prod_eq,closure_univ,closure_Ioo hS.ne]
  exact Set.EqOn.of_subset_closure (s := Ioo 0 S ×ˢ (univ : Set Space)) (fun q hq => h q hq.1)
    hf hg (prod_mono Ioo_subset_Icc_self subset_rfl) hs ⟨hp,mem_univ _⟩

/-! ### Optical fields at one angle -/

section Fields
variable {S K : ℝ} (B : BufferSlab S K) (θ : Sphere)

local notation "Jt" => Time.Domain.closedInterval B.pos
set_option quotPrecheck false in
local notation "𝓜" => Icc (0:ℝ) S ×ˢ (univ : Set Space)

/-- Jointly smooth functions of the slab and the angle are smooth at one angle. -/
theorem joint_contDiffOn {f : ℝ × Space → Sphere → ℝ} (hf : B.phase.JointFunction f) :
    ContDiffOn ℝ ∞ (fun p => f p θ) 𝓜 :=
  function_contDiff (PhaseSlab.joint_slab hf (mem_univ θ))

/-- Jointly smooth tensors are smooth at one angle. -/
theorem joint_tensorSmooth {r : ℕ} {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : B.phase.JointTensor T) : SmoothTensor Jt fun p => T p θ :=
  (hT.comp (chart_mem_maximalAtlas θ) (PositivePhase.preferred_angle (mem_univ θ))).regular
    (PositivePhase.preferred_angle (mem_univ θ))

theorem joint_kappa : B.phase.JointTensor fun p θ => one (B.phase.jet p θ).kappa :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_kappa hψ hθ⟩

theorem joint_v : B.phase.JointTensor fun p θ => one (B.phase.jet p θ).v :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_v hψ hθ⟩

theorem joint_eta : B.phase.JointTensor fun p θ => two (B.phase.jet p θ).eta :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_eta hψ hθ⟩

theorem joint_qn : B.phase.JointFunction fun p θ => (B.phase.jet p θ).qn :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_qn hψ hθ⟩

theorem joint_delta : B.phase.JointFunction fun p θ => (B.phase.jet p θ).delta :=
  .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_delta hψ hθ⟩

/-- A covector field is smooth when its tensor of rank one is smooth. -/
theorem covector_contDiffOn {J : Time.Domain} {a : ℝ × Space → Lin (ℝ × Space) ℝ}
    (ha : SmoothTensor J fun p => one (a p)) : ContDiffOn ℝ ∞ a (side J.carrier Space) := by
  refine contDiffOn_clm_apply.mpr fun X => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × Space) ℝ
    fun _ => X).contDiff.comp_contDiffOn (tensor_contDiff ha)

/-- The pairing of two covector fields in the spacetime metric is continuous. -/
theorem sharp_continuousOn {a a' : ℝ × Space → Lin (ℝ × Space) ℝ}
    (ha : SmoothTensor Jt fun p => one (a p)) (ha' : SmoothTensor Jt fun p => one (a' p)) :
    ContinuousOn (fun p => a p ((B.phase.jet p θ).sharp (a' p))) 𝓜 := by
  have h : ContDiffOn ℝ ∞ (fun p => (B.slab.metric p).inverse) 𝓜 := fun p hp => by
    have hi : (B.slab.metric p).IsInvertible := (B.phase.laws hp.1 (mem_univ θ)).invertible
    exact (hi.contDiffAt_map_inverse (n := ∞)).comp_contDiffWithinAt p
      (metric_contDiff B.slab p hp)
  exact ((covector_contDiffOn ha).clm_apply
    (h.clm_apply (covector_contDiffOn ha'))).continuousOn

end Fields
end Curvature.FIO.Face
