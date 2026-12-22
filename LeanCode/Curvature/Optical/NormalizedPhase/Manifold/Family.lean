import Curvature.Optical.NormalizedPhase.Identify
import Curvature.Optical.NormalizedPhase.Manifold.Slab

/-!
# The phase family of a normalized phase

For Lemma `st:fd119-1:slab`. The spacetime gradient of U at a fixed angle is `b⁻¹L`, so it
is null, and its component along T is `-b⁻¹ < 0`. The fields b, N, L and the Gram form of
`Dispersive.PhaseFamily` are b, V, L and G. The vector identities are stated through the
inclusion, whose differential at a point does not depend on the angle.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Space Sphere planeAt ChartPlane)
open NormalData (Event Family Model)
open Dispersive (angularD angularD_comp)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The phase on the product manifold. -/
def Product.lift (P : Product τ m I) (U : Family) (z : (P.domain × Space) × Sphere) : ℝ :=
  U (z.1.1.val,z.1.2,z.2)

namespace Phase

variable (h : Phase P U)
include h

/-- The local extensions in the product charts of `I × ℝ³ × S²`. -/
theorem smooth_lift : SmoothScalar ((A).prod (𝓡 2)) (P.lift U) := by
  rintro ⟨q,θ⟩ ⟨a,ν⟩ hq
  rw [extChartAt_prod] at hq
  obtain ⟨hq,hθ⟩ := hq
  have hθ' : θ ∈ (chartAt ChartPlane ν).source := by rwa [← extChartAt_source (𝓡 2)]
  have hg := Slab.product_iff.mp h.smooth (chartAt Space q.2) (chart_mem_maximalAtlas _)
    (chartAt ChartPlane ν) (chart_mem_maximalAtlas ν) q.1.val q.1.property q.2
    (mem_chart_source _ _) θ hθ'
  obtain ⟨O,f,ho,hO,hf,he⟩ := hg.open_extension
  let β : Event × ChartPlane → ℝ × Space × ChartPlane := fun z =>
    ((bwd a z.1).1,(bwd a z.1).2,z.2)
  have hβ : ContDiff ℝ ∞ β := by
    have hb := (bwd_smooth a).comp (contDiff_fst (𝕜 := ℝ) (E := Event) (F := ChartPlane))
    exact (contDiff_fst.comp hb).prodMk ((contDiff_snd.comp hb).prodMk contDiff_snd)
  have hc {z : (P.domain × Space) × Sphere} (hz : z.1 ∈ (extChartAt A a).source) :
      β (extChartAt ((A).prod (𝓡 2)) (a,ν) z) =
        (z.1.1.val,z.1.2,chartAt ChartPlane ν z.2) := by
    rw [extChartAt_prod]
    change ((bwd a (extChartAt A a z.1)).1,(bwd a (extChartAt A a z.1)).2,_) = _
    rw [bwd_chart hz]
    rfl
  refine ⟨f ∘ β,β ⁻¹' O,ho.preimage hβ.continuous,?_,
    hf.comp hβ.contDiffOn fun _ h => h,fun z hz hU => ?_⟩
  · rw [mem_preimage,hc hq]
    exact hO
  · rw [extChartAt_prod] at hz
    rw [mem_preimage,hc hz.1] at hU
    have hO' : ((z.1.1.val,z.1.2,chartAt ChartPlane ν z.2) : ℝ × Space × ChartPlane) ∈
        Slab.side I (Space × ChartPlane) ∩ O := ⟨⟨z.1.1.property,mem_univ _⟩,hU⟩
    rw [Function.comp_apply,hc hz.1,he hO']
    have hs : z.2 ∈ (chartAt ChartPlane ν).source := by
      rw [← extChartAt_source (𝓡 2)]
      exact hz.2
    exact congrArg (fun ω' => U (z.1.1.val,z.1.2,ω')) ((chartAt ChartPlane ν).left_inv hs)

variable (q : P.domain × Space) (θ : Sphere)

theorem lift_deriv (v : TangentSpace A q) :
    mvfderiv A (fun z => P.lift U (z,θ)) q v = P.dU U (incl q) θ (dι q v) :=
  P.restrict_deriv ((h.smooth_on θ).differentiableOn (by simp) _ (incl_mem q)) v

/-- The gradient of the phase is `b⁻¹L`. -/
theorem lift_gradient : dι q (gradient A P.field (fun z => P.lift U (z,θ)) q) =
    (P.b U (incl q) θ)⁻¹ • P.L U (incl q) θ := by
  refine P.restrict_gradient (F := fun p : Event => U (p.1,p.2,θ))
    ((h.smooth_on θ).differentiableOn (by simp) _ (incl_mem q)) fun X => ?_
  have hb := (h.b_pos (incl_mem q) θ).ne'
  rw [map_smul,smul_apply,h.L_pair (incl_mem q),smul_eq_mul,inv_mul_cancel_left₀ hb]
  rfl

/-- A normalized phase is a phase family on the time slab of the product. -/
theorem family : Dispersive.PhaseFamily (V := Space) A P.field P.domain P.clock
    (fun _ => Space) slice P.orientation (P.lift U) where
  toTimeSlab := P.timeSlab
  smooth_u := h.smooth_lift
  null q θ := by
    rw [Product.field_apply,h.lift_gradient,map_smul,map_smul,smul_apply,h.L_null (incl_mem q),
      smul_zero,smul_zero]
  negative q θ := by
    rw [h.lift_deriv,Product.normal_eq,← h.TU_eq (incl_mem q)]
    exact h.negative _ (incl_mem q) θ

theorem family_Tu : h.family.Tu q θ = P.TU U (incl q) θ := by
  rw [h.TU_eq (incl_mem q),← Product.normal_eq,← h.lift_deriv]
  rfl

/-- The null lapse of the phase family is b. -/
theorem family_b : h.family.b q θ = P.b U (incl q) θ := by
  rw [Dispersive.PhaseFamily.b,h.family_Tu,h.TU_b (incl_mem q),inv_neg,neg_neg,inv_inv]

theorem family_grad : dι q (h.family.grad q θ) = (0,P.grad U (incl q) θ) := by
  have hb := (h.b_pos (incl_mem q) θ).ne'
  have ht : mvfderiv A (fun z => P.lift U (z,θ)) q (normal A P.field P.clock q) =
      -(P.b U (incl q) θ)⁻¹ := (h.family_Tu q θ).trans (h.TU_b (incl_mem q) θ)
  rw [Dispersive.PhaseFamily.grad,Coarea.sliceGradient,map_add,map_smul,h.lift_gradient,ht,
    Product.normal_eq,Product.L,Product.V]
  ext1
  · simp [Product.T]
  · simp [Product.T,smul_smul,inv_mul_cancel₀ hb]

/-- The unit normal of the phase family is `(0,V)`. -/
theorem family_N : dι q (h.family.N q θ) = (0,P.V U (incl q) θ) := by
  rw [Dispersive.PhaseFamily.N,map_smul,h.family_grad,h.family_b,Product.V]
  simp

theorem family_L : dι q (h.family.L q θ) = P.L U (incl q) θ := by
  rw [Dispersive.PhaseFamily.L,map_add,h.family_N,Product.normal_eq]
  rfl

theorem family_db (v : planeAt θ) :
    h.family.db q θ v = angularD (P.b U (incl q)) θ v := by
  have he : h.family.b q = P.b U (incl q) := funext (h.family_b q)
  rw [Dispersive.PhaseFamily.db,he]

/-- The angular derivative of the unit normal is `(0,W)`. -/
theorem family_dN (v : planeAt θ) :
    dι q (h.family.dN q θ v) = (0,P.W U (incl q) θ v) := by
  have hV := P.angle_differentiable θ (incl_mem q) (h.smooth_V θ)
  obtain ⟨e,he⟩ := incl_invertible q
  let B : Space →L[ℝ] Event := (e.symm : Event →L[ℝ] TangentSpace A q).comp (.inr ℝ ℝ Space)
  have hN : h.family.N q = B ∘ P.V U (incl q) := by
    funext ν
    refine (incl_invertible q).injective ?_
    rw [h.family_N]
    change _ = dι q (e.symm (0,P.V U (incl q) ν))
    rw [← he]
    exact (e.apply_symm_apply _).symm
  have hd : h.family.dN q θ v = B (P.W U (incl q) θ v) := by
    rw [Dispersive.PhaseFamily.dN,hN]
    exact (angularD_comp B.differentiableAt hV v).trans (by rw [B.fderiv]; rfl)
  rw [hd]
  change dι q (e.symm (0,P.W U (incl q) θ v)) = _
  rw [← he]
  exact e.apply_symm_apply _

/-- The angular Gram form of the phase family is G. -/
theorem family_Gram (v w : planeAt θ) :
    h.family.Gram q θ v w = P.G U (incl q) θ v w := by
  rw [Dispersive.PhaseFamily.Gram,Product.field_apply,h.family_dN,h.family_dN,P.slice_pair]
  rfl

end Phase

end Curvature.Optical.NormalizedPhase
