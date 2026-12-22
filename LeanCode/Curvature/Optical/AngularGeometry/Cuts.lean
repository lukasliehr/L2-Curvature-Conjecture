import Curvature.Optical.AngularGeometry.PhaseAmbient
import Curvature.Optical.CutLevel.Basic

/-!
# The cuts of the phase on every slice

For `st:fm114-1:geometry`. On each slice, the ones at the included endpoints too, the phase has
nonzero slice differential. Its levels are embedded surfaces and their tangent space is the kernel
of `d(u|Σ_t)`, which is the screen plane `{T,N}^⊥` because `N = -b∇u` is spatial.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab
open CutLevel (Plane)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

/-- The screen plane `{T,N}^⊥`. -/
def plane (p : ℝ × M) (θ : A) : Submodule ℝ (ℝ × E) :=
  LinearMap.ker (D.metric p (D.T p)).toLinearMap ⊓ LinearMap.ker (D.metric p (P.N p θ)).toLinearMap

theorem mem_plane {X : ℝ × E} : X ∈ P.plane p θ ↔
    D.metric p (D.T p) X = 0 ∧ D.metric p (P.N p θ) X = 0 := Iff.rfl

/-- The differential of the phase on the slice. -/
def dslice (p : ℝ × M) (θ : A) : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ,E) (fun x => P.u (p.1,x,θ)) p.2

/-- The cut of the phase on the slice at time t. -/
def cut (t : ℝ) (θ : A) (c : ℝ) : Set M := {x | P.u (t,x,θ) = c}

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The lapse of `N = -b∇u` against the slice differential. -/
theorem N_pair (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    D.metric p (P.N p θ) X = -(P.b p θ * P.dslice p θ X.2) := by
  have h : D.slice p (P.gradU p θ) X.2 = P.dslice p θ X.2 := D.grad_pair hp (P.phase θ) X.2
  have h₁ : D.metric p (P.N p θ) X = -(D.n p)^2 * (0:ℝ) * X.1 +
      D.slice p (-(P.b p θ • P.gradU p θ)) X.2 := D.metric_apply p _ _
  rw [h₁,mul_zero,zero_mul,zero_add,map_neg,neg_apply,map_smul,smul_apply,smul_eq_mul,h]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem T_pair (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    D.metric p (D.T p) X = -(D.n p * X.1) := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have h : D.metric p (D.T p) X = -(D.n p)^2 * (D.n p)⁻¹ * X.1 + D.slice p (0:E) X.2 :=
    D.metric_apply p _ _
  rw [h,map_zero,zero_apply,add_zero]
  field_simp

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
variable {P} in
/-- The screen plane consists of the slice vectors in the kernel of `d(u|Σ_t)`. -/
theorem plane_iff (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {X : ℝ × E} :
    X ∈ P.plane p θ ↔ X.1 = 0 ∧ P.dslice p θ X.2 = 0 := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  have hb := (P.b_pos hp hθ).ne'
  rw [mem_plane,T_pair hp,P.N_pair hp,neg_eq_zero,neg_eq_zero,mul_eq_zero,mul_eq_zero,
    or_iff_right hn,or_iff_right hb]

variable {P} in
/-- The screen plane is the image of the projection. -/
theorem plane_proj (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {X : ℝ × E} :
    X ∈ P.plane p θ ↔ P.proj p θ X = X := by
  have hL := P.laws hp hθ
  constructor
  · rintro ⟨hT,hN⟩
    exact Jet.Laws.proj_eq ((hL.symm _ _).trans hT) ((hL.symm _ _).trans hN)
  · intro h
    rw [← h]
    exact ⟨hL.T_pair X,hL.N_pair X⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem slice_positive (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    0 < D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) := by
  rw [← P.rate_sq hp hθ]
  exact pow_pos (P.positive p hp θ hθ) 2

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The slice differential of the phase is not zero. -/
theorem dslice_ne (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : P.dslice p θ ≠ 0 := by
  intro h
  have h₁ : D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) = P.dslice p θ (P.gradU p θ) :=
    D.grad_pair hp (P.phase θ) _
  exact (P.slice_positive hp hθ).ne' (h₁.trans (by rw [h]; rfl))

omit [IsManifold 𝓘(ℝ,G) ∞ A] [FiniteDimensional ℝ E] in
/-- A smooth function on the slab restricts to a smooth function on every slice. -/
theorem slice_smooth {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) {t : ℝ} (ht : t ∈ J.carrier) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => f (t,x)) := by
  intro x
  have hχ : chartAt E x ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas x
  have hx := mem_chart_source E x
  have h : ContDiffOn ℝ ∞ (fun y => coord (chartAt E x) f (t,y)) (chartAt E x).target :=
    (hf _ hχ).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun y hy => ⟨⟨ht,mem_univ _⟩,mem_univ _,hy⟩
  have hc := h.contDiffAt ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hx))
  refine (hc.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hχ hx)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
  exact (coord_apply (p := (t,y)) hy f).symm

/-- The phase on one slice, with the slice metric. -/
def cutLevel {t : ℝ} (ht : t ∈ J.carrier) (hθ : θ ∈ O) : CutLevel E M where
  dimension := D.dimension
  h := D.h t
  metric := D.riemannian t ht
  W := univ
  isOpen := isOpen_univ
  U := -fun x => P.u (t,x,θ)
  smooth := (slice_smooth (P.smooth_phase hθ) ht).neg.contMDiffOn
  positive := fun x _ => by
    have h : gradient 𝓘(ℝ,E) (D.h t) (-fun x => P.u (t,x,θ)) x = -P.gradU (t,x) θ := by
      rw [gradient,mvfderiv_neg,map_neg]
      rfl
    rw [h]
    change 0 < D.slice (t,x) (-P.gradU (t,x) θ) (-P.gradU (t,x) θ)
    rw [map_neg,map_neg,neg_apply,neg_neg]
    exact P.slice_positive (p := (t,x)) ht hθ

theorem cutLevel_eq {t : ℝ} (ht : t ∈ J.carrier) (hθ : θ ∈ O) (c : ℝ) :
    (P.cutLevel ht hθ).level c = P.cut t θ c := by
  ext x
  change x ∈ univ ∧ - -P.u (t,x,θ) = c ↔ P.u (t,x,θ) = c
  rw [neg_neg]
  exact and_iff_right (mem_univ x)

variable {P}

/-- Every cut is an embedded surface. -/
theorem cut_embedded {t : ℝ} (ht : t ∈ J.carrier) (hθ : θ ∈ O) (c : ℝ) :
    IsEmbeddedSlice (V := E) ℝ Plane (P.cut t θ c) :=
  P.cutLevel_eq ht hθ c ▸ (P.cutLevel ht hθ).embedded c

/-- The tangent space of a cut is the kernel of `d(u|Σ_t)`, which is the screen plane. -/
theorem cut_tangent {t : ℝ} (ht : t ∈ J.carrier) (hθ : θ ∈ O) (c : ℝ) :
    ∃ h : IsEmbeddedSlice (V := E) ℝ Plane (P.cut t θ c),
      letI := h.charted
      ∀ (q : P.cut t θ c) (v : E),
        ((∃ w, mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,E) (Subtype.val : P.cut t θ c → M) q w = v) ↔
          P.dslice (t,q) θ v = 0) ∧
        (P.dslice (t,q) θ v = 0 ↔ ((0:ℝ),v) ∈ P.plane (t,q) θ) := by
  let C := P.cutLevel ht hθ
  have key : ∀ S : Set M, S = C.level c → ∃ h : IsEmbeddedSlice (V := E) ℝ Plane S,
      letI := h.charted
      ∀ (q : S) (v : E), (∃ w, mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,E) (Subtype.val : S → M) q w = v) ↔
        mvfderiv 𝓘(ℝ,E) C.U q v = 0 := by
    rintro _ rfl
    exact ⟨C.embedded c,C.tangent_iff⟩
  obtain ⟨h,hh⟩ := key _ (P.cutLevel_eq ht hθ c).symm
  refine ⟨h,fun q v => ⟨(hh q v).trans ?_,?_⟩⟩
  · change mvfderiv 𝓘(ℝ,E) (-fun x => P.u (t,x,θ)) q v = 0 ↔ _
    rw [mvfderiv_neg,neg_apply,neg_eq_zero]
    rfl
  · exact ((plane_iff (p := (t,q.val)) (X := ((0:ℝ),v)) ht hθ).trans (and_iff_right rfl)).symm

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The screen plane has dimension two. -/
theorem plane_rank (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) : finrank ℝ (P.plane p θ) = 2 := by
  have h : P.plane p θ =
      (LinearMap.ker (P.dslice p θ).toLinearMap).map (LinearMap.inr ℝ ℝ E) := by
    ext X
    rw [plane_iff hp hθ,Submodule.mem_map]
    constructor
    · rintro ⟨h₀,h₁⟩
      exact ⟨X.2,h₁,Prod.ext h₀.symm rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨rfl,hv⟩
  have hk : finrank ℝ (LinearMap.ker (P.dslice p θ).toLinearMap) + 1 = finrank ℝ E :=
    Module.Dual.finrank_ker_add_one_of_ne_zero fun h₀ =>
      P.dslice_ne hp hθ (ContinuousLinearMap.coe_injective h₀)
  have he := (Submodule.equivMapOfInjective (LinearMap.inr ℝ ℝ E) LinearMap.inr_injective
    (LinearMap.ker (P.dslice p θ).toLinearMap)).finrank_eq
  rw [D.dimension] at hk
  rw [h,← he]
  omega

end Curvature.Optical.AngularGeometry.PositivePhase
