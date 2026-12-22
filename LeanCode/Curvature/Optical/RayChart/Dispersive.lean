import Curvature.Optical.NormalizedPhase.Manifold.Family
import Curvature.Optical.NormalizedPhase.SliceTransport

/-!
# The dispersive hypotheses of a normalized phase

For Theorem `st:active-optical:ray-chart:quantitative`. The lapse, the null lapse, the unit
normals and the Gram form of the phase family are those of the product, so (D1) to (D4) of
`st:dispersive:setting` are the pointwise bounds. The slice charts followed by the isometry of
the cotangent with the tangent plane give (D5).
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Ψ)
open Dispersive (angularD)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model

/-- The round isometry of `ℝ × T*_ωS²` with `ℝ × T_ωS²`. -/
def raiseLabel (θ : Sphere) : PhaseSpace θ ≃ₗᵢ[ℝ] Dispersive.Target θ :=
  LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℝ)
    { toFun := (InnerProductSpace.toDual ℝ (planeAt θ)).symm
      invFun := InnerProductSpace.toDual ℝ (planeAt θ)
      left_inv := (InnerProductSpace.toDual ℝ (planeAt θ)).apply_symm_apply
      right_inv := (InnerProductSpace.toDual ℝ (planeAt θ)).symm_apply_apply
      map_add' := map_add _
      map_smul' := fun c v => by simp
      norm_map' := (InnerProductSpace.toDual ℝ (planeAt θ)).symm.norm_map }

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The distance of the unit normals of the phase family in the slice metric. -/
theorem Phase.family_distance (h : Phase P U) (q : P.domain × Space) (θ ν : Sphere) :
    Coarea.vectorLength P.field (h.family.N q θ - h.family.N q ν) =
      P.length (incl q) (P.V U (incl q) θ - P.V U (incl q) ν) := by
  rw [Coarea.vectorLength,Product.field_apply,map_sub,h.family_N,h.family_N,Prod.mk_sub_mk,
    sub_self,P.slice_pair]
  rfl

/-- (D1) to (D5) on every interval of times, from the pointwise bounds and the slice charts. -/
theorem Phase.hypotheses (h : Phase P U) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/20)
    (hb : ∀ p ∈ P.slab, ∀ θ, |P.b U p θ - 1| + ‖angularD (P.b U p) θ‖ ≤ ε)
    (hG : ∀ p ∈ P.slab, ∀ θ, P.gramDefect U p θ ≤ ε)
    (hV : ∀ p ∈ P.slab, ∀ θ ν : Sphere,
      (1 - ε) * ‖θ.val - ν.val‖ ≤ P.length p (P.V U p θ - P.V U p ν) ∧
        P.length p (P.V U p θ - P.V U p ν) ≤ (1 + ε) * ‖θ.val - ν.val‖)
    (hc : ∀ t ∈ I, ∀ θ, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ U t θ)
    {K : Set ℝ} (hK : K.OrdConnected) (hI : K ⊆ I) : h.family.Hypotheses K ε := by
  refine ⟨hK,hI,h0,h1,fun q _ => ?_,fun q _ θ => ?_,fun q _ θ v w => ?_,fun q _ θ ν => ?_,
    fun r _ θ => ?_⟩
  · change Curvature.lapse A P.field P.clock q ∈ _
    rw [Product.lapse_eq]
    exact P.lapse _ (incl_mem q).1 _
  · have hd : h.family.db q θ = angularD (P.b U (incl q)) θ :=
      ContinuousLinearMap.ext fun v => h.family_db q θ v
    rw [Dispersive.PhaseFamily.D2At,h.family_b,hd]
    exact hb _ (incl_mem q) θ
  · rw [h.family_Gram]
    exact (Product.gramDefect_apply (P := P) v w).trans (by gcongr; exact hG _ (incl_mem q) θ)
  · rw [h.family_distance]
    exact hV _ (incl_mem q) θ ν
  · obtain ⟨e,he⟩ := hc r.val r.property θ
    refine ⟨e.trans (raiseLabel θ).toContinuousLinearEquiv.toDiffeomorph,funext fun x => ?_⟩
    change raiseLabel θ (e x) = _
    rw [he]
    rfl

end Curvature.Optical.NormalizedPhase
