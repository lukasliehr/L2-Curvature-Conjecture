import Curvature.Angular.CrossMap.Jacobian
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Optical.AngularGeometry.Joint

/-!
# Smooth optical slabs

For `st:fm136-1:optical-slab`. The slab is a normal product over `[0,S]` with an increasing
optical phase at every angle of the round sphere. The pointwise assertions of the definition hold
for every phase on a normal product. The slice differential of the phase is nonzero with kernel
`N^⊥`, the spacetime gradient is `-b⁻¹L`, and the screen is the tangent plane of the section.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere ChartPlane)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

/-- A smooth optical slab over a three-manifold. The lapse, the slice metrics and the phase have
local smooth extensions at the times 0 and S, and `Tu_ω = |∇u_ω| > 0` everywhere. -/
structure OpticalSlab (S : ℝ) (M : Type*) [TopologicalSpace M] [ChartedSpace Space M] where
  pos : 0 < S
  slab : NormalSlab (Time.Domain.closedInterval pos) Space M
  phase : PositivePhase slab ChartPlane (univ : Set Sphere)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

local notation "𝓢" => 𝓘(ℝ,E)

theorem metric_slice (D : NormalSlab J E M) (X Y : ℝ × E) :
    D.metric p X Y = -(D.n p)^2 * X.1 * Y.1 + D.slice p X.2 Y.2 := D.metric_apply p X Y

/-- The slice differential `d_x u` at a fixed angle. -/
def dx (p : ℝ × M) (θ : A) : E →L[ℝ] ℝ := mvfderiv 𝓢 (fun x => P.u (p.1,x,θ)) p.2

/-- The unit normal of the section in its slice, `N = (0,normal)`. -/
def normal (p : ℝ × M) (θ : A) : E := -(P.b p θ • P.gradU p θ)

theorem N_eq : P.N p θ = (0,normal P p θ) := rfl

/-- The section `{u = s}` of the slice at time t. -/
def cut (t s : ℝ) (θ : A) : Set M := {x | P.u (t,x,θ) = s}

/-- The null hypersurface `{u = s}` of the slab. -/
def sheet (s : ℝ) (θ : A) : Set (ℝ × M) := {p | p.1 ∈ J.carrier ∧ P.phase θ p = s}

/-- The screen `{X : g(X,T) = g(X,N) = 0}`. -/
def screen (p : ℝ × M) (θ : A) : Submodule ℝ (ℝ × E) :=
  LinearMap.ker ((D.metric p).flip (D.T p)).toLinearMap ⊓
    LinearMap.ker ((D.metric p).flip (P.N p θ)).toLinearMap

theorem mem_screen_iff {X : ℝ × E} :
    X ∈ screen P p θ ↔ D.metric p X (D.T p) = 0 ∧ D.metric p X (P.N p θ) = 0 := Iff.rfl

theorem mem_cut {t s : ℝ} {x : M} : x ∈ cut P t s θ ↔ P.phase θ (t,x) = s := Iff.rfl

section Pointwise

variable [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier)
include hp

/-- `g_t(∇u,X) = du(X)` for every slice vector. -/
theorem grad_pair (v : E) : D.slice p (P.gradU p θ) v = dx P p θ v := D.grad_pair hp _ v

/-- The slice gradient is the only vector with this property. -/
theorem grad_unique {w : E} (hw : ∀ v, D.slice p w v = dx P p θ v) : w = P.gradU p θ := by
  by_contra hne
  have h : 0 < D.slice p (w - P.gradU p θ) (w - P.gradU p θ) :=
    (D.riemannian p.1 hp).positive p.2 _ (sub_ne_zero.mpr hne)
  have he : D.slice p (w - P.gradU p θ) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => (hw v).trans (grad_pair P hp v).symm
  rw [he] at h
  exact h.false

theorem normal_pair (v : E) : D.slice p (normal P p θ) v = -(P.b p θ * dx P p θ v) := by
  rw [normal,map_neg,map_smul,neg_apply,smul_apply,grad_pair P hp,smul_eq_mul]

variable (hθ : θ ∈ O)
include hθ

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `N` is a unit vector. -/
theorem normal_unit : D.slice p (normal P p θ) (normal P p θ) = 1 := by
  have hr : D.rate p (P.phase θ) ≠ 0 := (P.positive p hp θ hθ).ne'
  have hq : D.slice p (P.gradU p θ) (P.gradU p θ) = D.rate p (P.phase θ)^2 :=
    (P.rate_sq hp hθ).symm
  rw [normal,map_neg,map_neg,map_smul,map_smul,neg_apply,smul_apply,hq,PositivePhase.b,
    smul_eq_mul,smul_eq_mul]
  field_simp

/-- `d_x u` does not vanish. -/
theorem dx_ne_zero : dx P p θ ≠ 0 := by
  intro h
  have hu := normal_unit P hp hθ
  rw [normal_pair P hp,h,zero_apply,mul_zero,neg_zero] at hu
  exact zero_ne_one hu

/-- The kernel of `d_x u` is the orthogonal complement of N. -/
theorem dx_ker (v : E) : dx P p θ v = 0 ↔ D.slice p v (normal P p θ) = 0 := by
  have hs : D.slice p v (normal P p θ) = D.slice p (normal P p θ) v :=
    (D.riemannian p.1 hp).symm p.2 _ _
  rw [hs,normal_pair P hp,neg_eq_zero,mul_eq_zero,or_iff_right (P.b_pos hp hθ).ne']

theorem dx_surjective : Function.Surjective (dx P p θ) :=
  LinearMap.surjective (f := (dx P p θ).toLinearMap)
    fun h => dx_ne_zero P hp hθ (ContinuousLinearMap.coe_injective h)

/-- The screen consists of the slice vectors tangent to the section. -/
theorem mem_screen {X : ℝ × E} : X ∈ screen P p θ ↔ X.1 = 0 ∧ dx P p θ X.2 = 0 := by
  have hn := (D.positive p.1 hp p.2).ne'
  have h1 : D.metric p X (D.T p) = -(D.n p * X.1) := by
    rw [metric_slice D]
    change -(D.n p)^2 * X.1 * (D.n p)⁻¹ + D.slice p X.2 0 = _
    rw [map_zero]
    field_simp
    ring
  have h2 : D.metric p X (P.N p θ) = D.slice p X.2 (normal P p θ) := by
    rw [metric_slice D,N_eq,mul_zero,zero_add]
  rw [mem_screen_iff,dx_ker P hp hθ,h1,h2,neg_eq_zero,mul_eq_zero]
  exact and_congr_left fun _ => or_iff_right hn

/-- The screen is a plane. -/
theorem screen_dim : finrank ℝ (screen P p θ) = 2 := by
  let ι : LinearMap.ker (dx P p θ).toLinearMap →ₗ[ℝ] screen P p θ :=
    ((LinearMap.inr ℝ ℝ E).comp (Submodule.subtype _)).codRestrict _
      fun v => (mem_screen P hp hθ).mpr ⟨rfl,v.property⟩
  have hi : Function.Injective ι := fun v w h =>
    Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h))
  have hs : Function.Surjective ι := fun X => by
    obtain ⟨h1,h2⟩ := (mem_screen P hp hθ).mp X.property
    exact ⟨⟨X.val.2,h2⟩,Subtype.ext (Prod.ext h1.symm rfl)⟩
  rw [← (LinearEquiv.ofBijective ι ⟨hi,hs⟩).finrank_eq]
  have h := (dx P p θ).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (dx_surjective P hp hθ),finrank_top,finrank_self,
    D.dimension] at h
  omega

end Pointwise

section Smooth

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem slice_invertible (hp : p.1 ∈ J.carrier) : (D.slice p).IsInvertible :=
  Chart.Form.invertible_of_injective fun u v huv => by
    by_contra hne
    have h : 0 < D.slice p (u - v) (u - v) :=
      (D.riemannian p.1 hp).positive p.2 _ (sub_ne_zero.mpr hne)
    have he : D.slice p (u - v) = 0 := by rw [map_sub,huv,sub_self]
    rw [he] at h
    exact h.false

section Function

variable {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) (hp : p.1 ∈ J.carrier)
include hf hp

omit [FiniteDimensional ℝ E] in
theorem differentiable_preferred : DifferentiableWithinAt ℝ (coord (preferred (E := E) p) f)
    (side J.carrier E) (coords (preferred p) p) :=
  (((hf _ (preferred_atlas p)) _ (mem_region.mpr
    ⟨hp,(preferred p).map_source (preferred_source p)⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_univ.prod (preferred p).open_target).mem_nhds
        ⟨mem_univ _,(preferred p).map_source (preferred_source p)⟩))).differentiableWithinAt
          (by simp)

/-- The spacetime differential along the unit normal of the slices. -/
theorem diff_T : diff J f p (D.T p) = D.rate p f := by
  have h := D.rate_chart hp (preferred_source (E := E) p) (differentiable_preferred hf hp)
  rwa [TIn,D.lapseIn_coords (preferred_source p)] at h

/-- The spacetime differential on slice vectors. -/
theorem diff_slice (D : NormalSlab J E M) (v : E) :
    diff J f p ((0:ℝ),v) = mvfderiv 𝓢 (fun x => f (p.1,x)) p.2 v := by
  have h := D.grad_pair hp f v
  change D.slice p (D.grad p f) v = _ at h
  rw [PositivePhase.grad_diff hf hp,(slice_invertible hp).self_apply_inverse] at h
  exact h

theorem diff_split (X : ℝ × E) : diff J f p X =
    D.n p * X.1 * D.rate p f + mvfderiv 𝓢 (fun x => f (p.1,x)) p.2 X.2 := by
  have hn := (D.positive p.1 hp p.2).ne'
  have hX : X = (D.n p * X.1) • D.T p + ((0:ℝ),X.2) := by
    refine Prod.ext ?_ ?_
    · change X.1 = D.n p * X.1 * (D.n p)⁻¹ + 0
      field_simp
      ring
    · change X.2 = (D.n p * X.1) • (0:E) + X.2
      rw [smul_zero,zero_add]
  conv_lhs => rw [hX]
  rw [map_add,map_smul,diff_T hf hp,diff_slice hf hp D,smul_eq_mul]

end Function

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The phase at a fixed angle is smooth up to the included endpoints. -/
theorem smooth_phase (hθ : θ ∈ O) : SmoothFunction J E (P.phase θ) := fun χ hχ => by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  refine (P.at_angle hχ hψ (PositivePhase.preferred_angle hθ)
    (P.smooth_uIn hχ hψ)).congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  rw [coord_apply hx]
  change _ = P.u (p.1,χ.symm (χ p.2),(chartAt G θ).symm (chartAt G θ θ))
  rw [χ.left_inv hx,(chartAt G θ).left_inv (mem_chart_source G θ)]
  rfl

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- `du(X) = -b⁻¹g(L,X)`, so that the spacetime gradient of the phase is `-b⁻¹L`. -/
theorem du_pair (X : ℝ × E) :
    diff J (P.phase θ) p X = -((P.b p θ)⁻¹ * D.metric p (P.L p θ) X) := by
  have hn := (D.positive p.1 hp p.2).ne'
  have hb := (P.b_pos hp hθ).ne'
  have hr : D.rate p (P.phase θ) = (P.b p θ)⁻¹ := (inv_inv _).symm
  have hL : P.L p θ = ((D.n p)⁻¹,normal P p θ) :=
    Prod.ext (add_zero _) (zero_add _)
  have hm : D.metric p (P.L p θ) X = -(D.n p * X.1) + D.slice p (normal P p θ) X.2 := by
    rw [hL,metric_slice D]
    field_simp
  rw [diff_split (D := D) (smooth_phase P hθ) hp,hr,hm,normal_pair P hp]
  change D.n p * X.1 * (P.b p θ)⁻¹ + dx P p θ X.2 = _
  field_simp
  ring

/-- The phase is constant along L. -/
theorem du_L : diff J (P.phase θ) p (P.L p θ) = 0 := by
  rw [du_pair P hp hθ]
  have h : D.metric p (P.L p θ) (P.L p θ) = 0 := (P.laws hp hθ).LL
  rw [h,mul_zero,neg_zero]

end Smooth

end Curvature.Optical.PhaseSlab
