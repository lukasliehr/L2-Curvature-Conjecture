import Curvature.Aggregation.CompactNormal.OwnNorms
import Curvature.Aggregation.OrientedGram.CrossForm
import Curvature.Aggregation.Prepared.Domain

/-!
# The hypotheses of the signed angular form on a prepared prefix

For Theorem `st:p1-signed:theorem`. If at every point of the slab one isometry `Q` satisfies
`‖d_ωN - Q‖ ≤ 1/2400` for all angles, then the components of the normal in an orthonormal frame
satisfy `(1-1/2400)|v| ≤ |d_ωM_X[v]| ≤ (1+1/2400)|v|`. The section bound `‖∇f(t)‖_{L²(P)} ≤ C_sec e`
gives `‖Π_ω∇f_ω‖_{L²(H_{v,ω})} ≤ C_sec e` on every face, since the projection is orthogonal and
`S ≤ 1`. Both hold on every prepared prefix, for either branch.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (length_nonneg le_mapNorm mapNorm)
open Optical.NormalData (Event)
open Optical.PhaseSlab (projN)
open SpectralSum (closedSlab mem_closedSlab)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-! ### The angular differential of the normal -/

/-- The components of a slice vector in the frame of the prefix, as a linear map. -/
def componentMap (x : Event) : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := X.frame.vector x
    map_add' := fun v w => by
      ext i
      change X.datum.slab.slice x (v + w) _ = X.datum.slab.slice x v _ + X.datum.slab.slice x w _
      rw [map_add,add_apply]
    map_smul' := fun a v => by
      ext i
      change X.datum.slab.slice x (a • v) _ = a * X.datum.slab.slice x v _
      rw [map_smul,smul_apply,smul_eq_mul] }

variable {x : Event} (hx : x.1 ∈ Icc 0 S)
include hx

/-- The normal at a fixed point is smooth in the angle. -/
theorem normal_angle : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (X.N x) := by
  have h : ContMDiffOn (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,Space) ∞
      (fun z : (ℝ × Space) × Sphere => X.N z.1 z.2) (closedSlab S ×ˢ univ) := X.normal_smooth
  exact h.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    fun θ => ⟨mem_closedSlab.mpr hx,mem_univ θ⟩

/-- The length of `d_ωM_X[v]` is the metric length of `d_ωN[v]`. -/
theorem norm_differential (θ : Sphere) (v : planeAt θ) :
    ‖angularD (X.normalVec x) θ v‖ = X.datum.slab.length x (angularD (X.N x) θ v) :=
  (congrArg norm (PhaseSlab.angularD_clm (X.componentMap x) (X.normal_angle hx θ) v)).trans
    (X.frame.vector_norm hx _)

/-- The orthogonal projection onto the screen does not increase the length. -/
theorem screen_length_le (θ : Sphere) (v : Space) :
    X.datum.slab.length x (projN X.phase x θ v) ≤ X.datum.slab.length x v :=
  X.comparedSlab.projN_length hx θ v

omit hx

/-- One isometry with `‖d_ωN - Q‖ ≤ 1/2400` for all angles at every point of the slab gives the
bounds of the angular differentials of `M_X`. -/
theorem differential_of (h : ∀ x : Event, x.1 ∈ Icc 0 S → ∃ Q : Space →L[ℝ] Space,
      (∀ v w, X.datum.slab.slice x (Q v) (Q w) = ⟪v,w⟫) ∧ ∀ θ : Sphere,
        mapNorm X.datum.slab x (angularD (X.N x) θ - Q.comp (planeAt θ).subtypeL) ≤ 1/2400) :
    X.NormalDifferential := by
  intro x hx θ v
  obtain ⟨Q,h₁,h₂⟩ := h x hx
  have h₃ : X.datum.slab.length x (Q v) = ‖v‖ := by
    change √(X.datum.slab.slice x (Q v) (Q v)) = ‖(v : Space)‖
    rw [h₁,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨w,hw⟩ : ∃ w, w = (angularD (X.N x) θ - Q.comp (planeAt θ).subtypeL) v := ⟨_,rfl⟩
  have h₄ : X.datum.slab.length x w ≤ 1/2400 * ‖v‖ := hw ▸ (le_mapNorm X.datum.slab x _ v).trans
    (mul_le_mul_of_nonneg_right (h₂ θ) (norm_nonneg v))
  have h₅ : Q v + w = angularD (X.N x) θ v := by
    rw [hw]
    exact add_sub_cancel (Q v) _
  have h₆ : angularD (X.N x) θ v + (-1:ℝ) • w = Q v := by
    rw [← h₅]
    module
  have h₇ : X.datum.slab.length x ((-1:ℝ) • w) = X.datum.slab.length x w := by
    rw [PhaseSlab.length_smul,abs_neg,abs_one,one_mul]
  have h₈ := PhaseSlab.length_add_le (D := X.datum.slab) hx (Q v) w
  have h₉ := PhaseSlab.length_add_le (D := X.datum.slab) hx (angularD (X.N x) θ v) ((-1:ℝ) • w)
  rw [h₅,h₃] at h₈
  rw [h₆,h₃,h₇] at h₉
  rw [X.norm_differential hx]
  constructor <;> linarith

end SignedPrefix

/-! ### The screen gradient on the faces -/

section Faces

variable {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η} {κ : ProductConstants}
    {Xo Yo : Event → Sphere → Tensor Space 0 2} {lo hi : ℝ}

/-- `‖Π_ω∇f_ω‖_{L²(H_{v,ω})} ≤ C_sec e` for every level and every angle. -/
theorem ProductField.screen_faces (F : ProductField κ X Xo Yo lo hi) (r : ℕ) (v : ℝ) (θ : Sphere) :
    eLpNorm (fun x => X.datum.slab.length x (projN X.phase x θ
      (X.datum.slab.grad x fun y => X.f r y θ))) 2 (X.faceMeasure v θ) ≤
        ENNReal.ofReal (κ.Csec * X.e r) := by
  have h₁ : X.charted.own univ 2 (fun q θ => X.charted.gradient (fun q => X.f r q θ) q) ≤
      ENNReal.ofReal (κ.Csec * X.e r) :=
    CompactNormal.section_own (CompactNormal.gradient_borel X.frame (F.interval.symbol r).f_joint)
      fun t ht v θ _ => F.gradient r θ v t ht
  refine le_trans (eLpNorm_mono_ae_real ?_) ((X.charted.le_own (mem_univ θ) v).trans h₁)
  filter_upwards [PhaseSlab.face_ae X.phase (mem_univ θ) v] with x hx
  rw [Real.norm_of_nonneg (length_nonneg _ _ _)]
  exact X.screen_length_le hx.1 θ _

end Faces

/-! ### Prepared prefixes -/

namespace PreparedData

variable {C : PreparedChoices p} {S η : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (d : PreparedData C X)
include d

/-- The isometry of field (1) gives the bounds of the angular differentials for either branch. -/
theorem normalDifferential : X.NormalDifferential := X.differential_of fun x hx => by
  obtain ⟨Q,h₁,h₂⟩ := d.sectors.isometry hx x.2
  exact ⟨Q,h₁,fun θ => (le_add_of_nonneg_left (length_nonneg _ _ _)).trans (h₂ X.branch θ)⟩

end PreparedData

end Curvature.Aggregation
