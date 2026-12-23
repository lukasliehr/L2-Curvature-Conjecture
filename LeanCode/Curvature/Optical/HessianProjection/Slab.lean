import Curvature.Geometry.SlabMetric.Curvature
import Curvature.Optical.AngularGeometry.JetMap
import Curvature.Optical.HessianProjection.Family
import Curvature.Optical.HessianProjection.OnePhase
import Curvature.Optical.HessianProjection.Pair
import Curvature.Optical.HessianProjection.SlabGerms
import Curvature.Strategy.Provisional.JointPhase

/-!
# The setting as a null setting

For `st:PIV-B2:setting`. The normal product `J × ℝ³` with its time faces is a temporal slab, and the
phases of a positive family form a family in the sense of `st:A-exact:notation`. At every point the
inclusion into `ℝ × ℝ³` maps the first order data of the null setting to the data of the normal
product. The pair vector called `T` in `st:A-exact:notation` is the vector `U`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open Angular (Space Sphere ChartPlane)
open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open Coarea (NullSetting sliceGradient)
open HessianProjection (jet nabla Pair.s)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open Slab (side)

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {J : Time.Domain} {D : NormalSlab J Space Space}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) (θ θ' : Sphere)

/-- The phases on the product manifold. -/
def lift (z : (J × Space) × Sphere) : ℝ := P.phase z.2 (incl z.1)

theorem lift_smooth : SmoothScalar ((A).prod (𝓡 2)) (lift P) :=
  Strategy.Provisional.lift_smooth (U := P.u) <| Slab.product_iff.mpr
    fun χ hχ ξ hξ t ht x hx ν hν => P.smooth χ hχ ξ hξ t ht x hx ν ⟨hν,mem_univ _⟩

variable (q : J × Space)

theorem lift_deriv (v : TangentSpace A q) : mvfderiv A (fun z => lift P (z,θ)) q v =
    diff J (P.phase θ) (incl q) (dι q v) :=
  (slabMetric D).restrict_deriv (F := P.phase θ)
    (((phase_smooth P θ) _ (incl_mem q)).regular (incl_mem q) |>.differentiableWithinAt (by simp)) v

theorem lift_time : mvfderiv A (fun z => lift P (z,θ)) q
    (normal A (slabMetric D).field (cutClock J) q) = (P.b (incl q) θ)⁻¹ := by
  rw [lift_deriv,SlabMetric.normal_eq,slab_T,
    diff_T (P.smooth_phase (mem_univ θ)) (incl_mem q).1,PositivePhase.b,inv_inv]

theorem lift_gradient : dι q (gradient A (slabMetric D).field (fun z => lift P (z,θ)) q) =
    -(P.b (incl q) θ)⁻¹ • P.L (incl q) θ := by
  refine (slabMetric D).restrict_gradient (F := P.phase θ)
    (((phase_smooth P θ) _ (incl_mem q)).regular (incl_mem q) |>.differentiableWithinAt (by simp))
    fun X => ?_
  have h := du_pair P (incl_mem q).1 (mem_univ θ) X
  rw [slab_metric,map_smul,smul_apply,smul_eq_mul,neg_mul]
  exact h.symm

/-- The slice gradient of the phase. -/
theorem lift_slice : dι q (sliceGradient A (slabMetric D).field (cutClock J)
    (fun z => lift P (z,θ)) q) = (0,P.gradU (incl q) θ) := by
  have hb := (P.b_pos (p := incl q) (incl_mem q).1 (mem_univ θ)).ne'
  rw [Coarea.sliceGradient,map_add,map_smul,lift_gradient,lift_time,SlabMetric.normal_eq,slab_T,
    PositivePhase.L,PositivePhase.N]
  ext1
  · simp
  · simp [NormalSlab.T,smul_smul,inv_mul_cancel₀ hb]

/-- The temporal slab `J × ℝ³` with the phase at one angle. -/
theorem nullSetting : NullSetting (V := Space) A (slabMetric D).field J (cutClock J)
    (fun _ => Space) slice (fun z => lift P (z,θ)) where
  toTemporalSlab := (slabMetric D).temporal
  smooth_t := cut_clock
  smooth_u := (lift_smooth P).fixed θ
  regular q h := by
    have h₁ := lift_slice P θ q
    rw [h,map_zero] at h₁
    have h₂ : P.gradU (incl q) θ = 0 := (congrArg Prod.snd h₁).symm
    have h₃ : D.rate (incl q) (P.phase θ) ^ 2 =
        D.slice (incl q) (P.gradU (incl q) θ) (P.gradU (incl q) θ) :=
      P.rate_sq (p := incl q) (incl_mem q).1 (mem_univ θ)
    rw [h₂,map_zero] at h₃
    exact (P.positive (incl q) (incl_mem q).1 θ (mem_univ θ)).ne'
      ((pow_eq_zero_iff two_ne_zero).mp h₃)

/-! ### The fields of one phase -/

theorem null_T : dι q ((nullSetting P θ).T q) = D.T (incl q) := (slabMetric D).normal_eq q

theorem null_n : (nullSetting P θ).n q = D.n (incl q) := (slabMetric D).lapse_eq q

theorem null_b : (nullSetting P θ).b q = P.b (incl q) θ := by
  have hp := (incl_mem q).1
  have h : (slabMetric D).field q ((nullSetting P θ).grad q) ((nullSetting P θ).grad q) =
      D.rate (incl q) (P.phase θ) ^ 2 := by
    rw [SlabMetric.field_apply,lift_slice,slab_metric,metric_slice]
    refine Eq.trans ?_ (P.rate_sq (p := incl q) hp (mem_univ θ)).symm
    change -(D.n (incl q))^2 * 0 * 0 + D.slice (incl q) _ _ = D.slice (incl q) _ _
    ring
  have hr : 0 < D.rate (incl q) (P.phase θ) := P.positive (incl q) hp θ (mem_univ θ)
  rw [NullSetting.b]
  refine (congrArg (fun x => (√x)⁻¹) h).trans ?_
  rw [Real.sqrt_sq hr.le]
  rfl

theorem null_optical : (nullSetting P θ).Optical := fun q => by
  rw [null_b]
  exact lift_time P θ q

theorem null_N : dι q ((nullSetting P θ).N q) = P.N (incl q) θ := by
  rw [NullSetting.N,map_smul,lift_slice,null_b,PositivePhase.N,Prod.smul_mk,smul_zero,neg_smul]

theorem null_L : dι q ((nullSetting P θ).L q) = P.L (incl q) θ := by
  rw [NullSetting.L,map_add,null_T,null_N]
  rfl

/-- The covariant derivatives agree on fields with smooth components. -/
theorem null_der {Y : ∀ q : J × Space, TangentSpace A q} {F : Event → Event}
    (hF : Slab.Smooth J.carrier F) (hY : ∀ q, dι q (Y q) = F (incl q)) (v : TangentSpace A q) :
    dι q ((nullSetting P θ).der Y q v) = D.cov (incl q) F (dι q v) :=
  ((slabMetric D).connection hF hY q v).trans
    (DFunLike.congr_fun (slab_cov D F (incl q)) (dι q v))

private theorem log_deriv (D : NormalSlab J Space Space) {f : (J × Space) → ℝ} {F : Event → ℝ}
    (hF : Slab.Smooth J.carrier F)
    (hf : ∀ q, f q = F (incl q)) (h₀ : ∀ p : Event, p.1 ∈ J.carrier → F p ≠ 0)
    (v : TangentSpace A q) : mvfderiv A (fun q => Real.log (f q)) q v =
      diff J (fun p => Real.log (F p)) (incl q) (dι q v) := by
  have he : (fun q => Real.log (f q)) = (fun p => Real.log (F p)) ∘ incl :=
    funext fun q => congrArg Real.log (hf q)
  have hl : Slab.Smooth J.carrier fun p => Real.log (F p) := fun p hp =>
    (hF p hp).postcomp hp isOpen_ne (h₀ p hp.1) fun x hx =>
      (Real.contDiffAt_log.mpr hx).contDiffWithinAt
  rw [he]
  exact (slabMetric D).restrict_deriv (F := fun p => Real.log (F p))
    ((hl _ (incl_mem q)).regular (incl_mem q) |>.differentiableWithinAt (by simp)) v

/-- The first order data of the null setting are the data of the normal product. In particular
`χ, ζ, k, κ, Θ, d` and the screen projections of the two settings agree. -/
theorem related : (P.jet (incl q) θ).Laws ∧
    Jet.Related (V := Event) (dι q) (jet (nullSetting P θ) q) (P.jet (incl q) θ) :=
  ⟨P.laws (incl_mem q).1 (mem_univ θ),
  { g := fun X Y => SlabMetric.field_apply (P := slabMetric D) X Y
    T := null_T P θ q
    N := null_N P θ q
    DT := fun X => null_der P θ q (T_smooth (D := D)) (null_T P θ) X
    DL := fun X => null_der P θ q (L_smooth P θ) (null_L P θ) X
    dn := fun X => log_deriv q D (TransportCap.lapse_regular D) (null_n P θ)
      (fun p hp => (D.positive p.1 hp p.2).ne') X
    db := fun X => log_deriv q D (b_smooth P θ) (null_b P θ)
      (fun _ hp => (P.b_pos hp (mem_univ θ)).ne') X }⟩

/-- `∇` on spatial fields, in particular `∇N` and `α = ∇_NN`. -/
theorem null_nabla {Y : ∀ q : J × Space, TangentSpace A q} {F : Event → Space}
    (hF : Slab.Smooth J.carrier fun p => ((0:ℝ),F p)) (hY : ∀ q, dι q (Y q) = (0,F (incl q)))
    (v : TangentSpace A q) :
    dι q (nabla (nullSetting P θ) Y q v) = (0,covE D (incl q) F (dι q v)) := by
  rw [covE_projection D (incl_mem q).1,HessianProjection.nabla,map_add,map_smul,
    null_der P θ q hF hY,null_T,SlabMetric.field_apply,null_der P θ q hF hY,null_T]
  rfl

theorem null_alpha : dι q (HessianProjection.alpha (nullSetting P θ) q) =
    (0,alpha P (incl q) θ) := by
  rw [HessianProjection.alpha,null_nabla P θ q (N_smooth P θ) (null_N P θ),null_N]
  rfl

/-! ### Two phases -/

theorem null_s : HessianProjection.Pair.s (nullSetting P θ) (nullSetting P θ') q =
    s P (incl q) θ θ' := by
  rw [HessianProjection.Pair.s,SlabMetric.field_apply,null_N,null_N,slab_metric]
  exact D.space_space _ _ _

/-- The pair functions and vectors of `st:A-exact:notation`. The vector called `T` there is `U`. -/
theorem null_pair (l l' : ℝ) :
    HessianProjection.Pair.Φ (nullSetting P θ) (nullSetting P θ') l l' q =
      Φ P (incl q) θ θ' l l' ∧
    HessianProjection.Pair.q (nullSetting P θ) (nullSetting P θ') q =
      Canonical.q P (incl q) θ θ' ∧
    HessianProjection.Pair.sinSq (nullSetting P θ) (nullSetting P θ') q = sinSq P (incl q) θ θ' ∧
    dι q (HessianProjection.Pair.T (nullSetting P θ) (nullSetting P θ') q) =
      (0,U P (incl q) θ θ') ∧
    dι q (HessianProjection.Pair.V (nullSetting P θ) (nullSetting P θ') q) =
      (0,V P (incl q) θ θ') := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rw [HessianProjection.Pair.q,null_s,Canonical.q]
  · rw [HessianProjection.Pair.sinSq,null_s,sinSq]
  · rw [HessianProjection.Pair.T,map_sub,map_smul,null_N,null_N,null_s]
    exact Prod.ext (by simp [PositivePhase.N]) rfl
  · rw [HessianProjection.Pair.V,map_sub,map_smul,null_N,null_N,null_s]
    exact Prod.ext (by simp [PositivePhase.N]) rfl

/-! ### The slab of the setting -/

namespace Setting

variable {T₀ : ℝ} (W : Setting T₀)

/-- The optical family is a family in the sense of `st:A-exact:notation`. -/
theorem family : HessianProjection.Family (V := Space) A (slabMetric W.slab).field W.pos
    (cutClock (Time.Domain.closedInterval W.pos)) (fun _ => Space) slice (lift W.phase) where
  slab := (slabMetric W.slab).temporal
  clock := cut_clock
  smooth := lift_smooth W.phase
  optical θ q := by
    have h := null_optical W.phase θ q
    rw [NullSetting.b,inv_inv] at h
    exact h
  positive θ q := by
    rw [lift_time]
    exact inv_pos.mpr (W.phase.b_pos (incl_mem q).1 (mem_univ θ))

/-- The clock has the inverse squared length `-n⁻²`, its levels are the embedded slices, which have
no boundary, and the two time faces exhaust the boundary. The time normal is `n⁻¹∂_t`. -/
theorem clock (q : Time.Domain.closedInterval W.pos × Space) :
    clockSquare A (slabMetric W.slab).field (cutClock _) q = -((W.slab.n (incl q))⁻¹)^2 ∧
    dι q (normal A (slabMetric W.slab).field (cutClock _) q) = ((W.slab.n (incl q))⁻¹,0) ∧
    (∀ r : Time.Domain.closedInterval W.pos, Topology.IsEmbedding (slice r) ∧
      range (slice r) = {q | cutClock _ q = r.val} ∧ BoundarylessManifold 𝓘(ℝ,Space) Space) ∧
    ((A).IsBoundaryPoint q ↔ q.1.val = 0 ∨ q.1.val = T₀) := by
  have h := (slabMetric W.slab).temporal
  refine ⟨(slabMetric W.slab).clock_square q,(slabMetric W.slab).normal_eq q,
    fun r => ⟨h.embedding r,h.levels r,inferInstance⟩,(h.boundary q).trans ?_⟩
  change q.1.val ∈ Icc 0 T₀ \ interior (Icc 0 T₀) ↔ _
  rw [interior_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra! hc
    exact h₂ ⟨lt_of_le_of_ne h₁.1 hc.1.symm,lt_of_le_of_ne h₁.2 hc.2⟩
  · rintro (h₁ | h₁)
    · exact ⟨⟨h₁.ge,h₁.trans_le W.pos.le⟩,fun h₂ => h₂.1.ne' h₁⟩
    · exact ⟨⟨W.pos.le.trans_eq h₁.symm,h₁.le⟩,fun h₂ => h₂.2.ne h₁⟩

end Setting

end Curvature.Optical.Canonical
