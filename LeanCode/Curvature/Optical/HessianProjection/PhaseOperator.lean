import Curvature.Optical.HessianProjection.SliceOperators

/-!
# The spatial phase differential operator

Definition `st:fm144-1:spatial-operator`. On a relatively open part `Ω` of the slab with `h > 0`
the operator is `𝓑_U H = -(i/λ) Div₄((bH/h)U)`, where the divergence acts separately on the real and
imaginary parts. It depends only on the values on `Ω`, it is linear over `ℂ` and it maps `C¹(Ω;ℂ)`
to `C⁰(Ω;ℂ)`. All classes are taken in the slab charts, up to the included time faces.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) (θ θ' : A) (l : ℝ)

local notation "𝓢" => 𝓘(ℝ,E)

/-- `𝓑_U H = -(i/λ) Div₄((bH/h)U)`, on the real and imaginary parts. -/
def phaseOperator (H : ℝ × M → ℂ) (p : ℝ × M) : ℂ :=
  -(Complex.I / l) * complexDiv4 D
    (fun q => (P.b q θ * (H q).re / sinSq P q θ θ') • U P q θ θ')
    (fun q => (P.b q θ * (H q).im / sinSq P q θ θ') • U P q θ θ') p

/-- The weight `b/h`. -/
def phaseWeight (q : ℝ × M) : ℝ := P.b q θ / sinSq P q θ θ'

variable {θ θ' l} {Ω : Set (ℝ × M)} {m : ℕ} {p : ℝ × M} [IsManifold 𝓘(ℝ,G) ∞ A]

theorem smooth_b (hθ : θ ∈ O) : SmoothFunction J E fun q => P.b q θ := fun χ hχ => by
  refine ((P.smooth_logb hθ χ hχ).exp).congr fun z hz => ?_
  exact (Real.exp_log (P.b_pos (p := (z.1,χ.symm z.2)) hz.1.1 hθ)).symm

variable (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hθ hθ'

theorem smooth_sinSq : SmoothFunction J E fun q => sinSq P q θ θ' := fun χ hχ =>
  contDiffOn_const.sub ((smooth_s P hθ hθ' χ hχ).pow 2)

variable (hΩ : RelOpen J Ω) (hs : Ω ⊆ domain P θ θ')
include hs

theorem regular_weight : RegularOn E J m (phaseWeight P θ θ') Ω := by
  refine ((regular_of_smooth (smooth_b P hθ) m Ω).smul
    ((regular_of_smooth (smooth_sinSq P hθ hθ') m Ω).inv fun q hq => (hs hq).2.ne')).congr
      fun q _ => ?_
  exact div_eq_mul_inv _ _

include hΩ

/-- The operator in terms of derivatives of the product `(b/h)H`. -/
theorem phaseOperator_eq {H : ℝ × M → ℂ} (hH : RegularOn E J m H Ω) (hm : 1 ≤ m) (hp : p ∈ Ω) :
    phaseOperator P θ θ' l H p = -(Complex.I / l) *
      (diff J (fun q => phaseWeight P θ θ' q • H q) p ((0:ℝ),U P p θ θ') +
        (phaseWeight P θ θ' p * div4 D (fun q => U P q θ θ') p : ℝ) * H p) := by
  have ht : p.1 ∈ J.carrier := hΩ.time hp
  have hU : SliceDiff (fun q => U P q θ θ') p := slice_diff (smooth_U P hθ hθ') ht
  have hw := regular_weight (m := m) P hθ hθ' hs
  have h₀ (L : ℂ →L[ℝ] ℝ) : div4 D (fun q => (P.b q θ * L (H q) / sinSq P q θ θ') • U P q θ θ') p =
      phaseWeight P θ θ' p * L (H p) * div4 D (fun q => U P q θ θ') p +
        L (diff J (fun q => phaseWeight P θ θ' q • H q) p ((0:ℝ),U P p θ θ')) := by
    have hr : RegularOn E J m (fun q => P.b q θ * L (H q) / sinSq P q θ θ') Ω :=
      (hw.smul (hH.comp_linear L)).congr fun q _ => mul_div_right_comm _ _ _
    have hd := hr.slice hΩ hp hm
    have he : diff (E := E) J (fun q => P.b q θ * L (H q) / sinSq P q θ θ') p =
        L.comp (diff J (fun q => phaseWeight P θ θ' q • H q) p) := by
      rw [← (hw.smul hH).diff_linear hΩ hp hm L]
      refine congrArg (fun f => diff J f p) (funext fun q => ?_)
      rw [map_smul]
      exact mul_div_right_comm _ _ _
    have h₁ := div4_smul (D := D) ht hU (f := fun q => P.b q θ * L (H q) / sinSq P q θ θ')
      hd.mdifferentiableAt
    rw [h₁]
    refine congrArg₂ (· + ·) (congrArg (· * _) (mul_div_right_comm _ _ _)) ?_
    have h₂ : mvfderiv 𝓢 (fun x => P.b (p.1,x) θ * L (H (p.1,x)) / sinSq P (p.1,x) θ θ') p.2 =
        (diff J (fun q => P.b q θ * L (H q) / sinSq P q θ θ') p).comp (.inr ℝ ℝ E) := by
      rw [mvfderiv,hd.mfderiv]
      rfl
    rw [h₂,he]
    rfl
  rw [phaseOperator,complexDiv4]
  refine congrArg (-(Complex.I / l) * ·) ?_
  have h₁ := h₀ Complex.reCLM
  have h₂ := h₀ Complex.imCLM
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at h₁ h₂
  rw [h₁,h₂]
  apply Complex.ext
  · simp [Coarea.complexPart]
    ring
  · simp [Coarea.complexPart]
    ring

/-- The operator depends only on the values on `Ω`. -/
theorem phaseOperator_congr {H H' : ℝ × M → ℂ} (hH : RegularOn E J m H Ω) (hm : 1 ≤ m)
    (h : ∀ q ∈ Ω, H' q = H q) (hp : p ∈ Ω) :
    phaseOperator P θ θ' l H' p = phaseOperator P θ θ' l H p := by
  rw [phaseOperator_eq P hθ hθ' hΩ hs (hH.congr h) hm hp,phaseOperator_eq P hθ hθ' hΩ hs hH hm hp,
    h p hp,hΩ.diff_congr hp (f := fun q => phaseWeight P θ θ' q • H q)
      (f' := fun q => phaseWeight P θ θ' q • H' q) fun q hq => by rw [h q hq]]

theorem phaseOperator_add {H H' : ℝ × M → ℂ} (hH : RegularOn E J m H Ω)
    (hH' : RegularOn E J m H' Ω) (hm : 1 ≤ m) (hp : p ∈ Ω) :
    phaseOperator P θ θ' l (fun q => H q + H' q) p =
      phaseOperator P θ θ' l H p + phaseOperator P θ θ' l H' p := by
  have hw := regular_weight (m := m) P hθ hθ' hs
  have he : (fun q => phaseWeight P θ θ' q • (H q + H' q)) =
      fun q => phaseWeight P θ θ' q • H q + phaseWeight P θ θ' q • H' q :=
    funext fun q => smul_add _ _ _
  rw [phaseOperator_eq P hθ hθ' hΩ hs (hH.add hH') hm hp,phaseOperator_eq P hθ hθ' hΩ hs hH hm hp,
    phaseOperator_eq P hθ hθ' hΩ hs hH' hm hp,he,
    (hw.smul hH).diff_add hΩ hp (hw.smul hH') hm,add_apply]
  ring

theorem phaseOperator_smul (c : ℂ) {H : ℝ × M → ℂ} (hH : RegularOn E J m H Ω) (hm : 1 ≤ m)
    (hp : p ∈ Ω) :
    phaseOperator P θ θ' l (fun q => c * H q) p = c * phaseOperator P θ θ' l H p := by
  have hw := regular_weight (m := m) P hθ hθ' hs
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  have hL (z : ℂ) : L z = c * z := rfl
  have hc : RegularOn E J m (fun q => c * H q) Ω := hH.comp_linear L
  have he : (fun q => phaseWeight P θ θ' q • (c * H q)) =
      fun q => L (phaseWeight P θ θ' q • H q) := funext fun q => by rw [map_smul,hL]
  rw [phaseOperator_eq P hθ hθ' hΩ hs hc hm hp,
    phaseOperator_eq P hθ hθ' hΩ hs hH hm hp,he,(hw.smul hH).diff_linear hΩ hp hm L]
  rw [ContinuousLinearMap.comp_apply,hL]
  ring

/-- The operator maps `C¹(Ω;ℂ)` to `C⁰(Ω;ℂ)`. -/
theorem phaseOperator_continuous {H : ℝ × M → ℂ} (hH : RegularOn E J m H Ω) (hm : 1 ≤ m) :
    ContinuousOn (phaseOperator P θ θ' l H) Ω := by
  have hw := regular_weight (m := m) P hθ hθ' hs
  have hU := smooth_U P hθ hθ'
  have hd := (regular_of_smooth (smooth_div4 (D := D) hU) m Ω).continuousOn hΩ
  refine ContinuousOn.congr ?_ fun q hq => phaseOperator_eq P hθ hθ' hΩ hs hH hm hq
  refine continuousOn_const.mul (((hw.smul hH).diff_continuous hΩ hm hU).add ?_)
  exact (Complex.continuous_ofReal.comp_continuousOn ((hw.continuousOn hΩ).mul hd)).mul
    (hH.continuousOn hΩ)

end Curvature.Optical.Canonical

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab

/-! ### The operator between the function spaces on `Ω` -/

section Spaces

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {Ω : Set (ℝ × M)} {m : ℕ}

/-- The extension by zero of a function on `Ω`. -/
def zeroExtend (H : Ω → ℂ) : ℝ × M → ℂ := Function.extend Subtype.val H 0

omit [TopologicalSpace M] in
theorem zeroExtend_apply (H : Ω → ℂ) (q : Ω) : zeroExtend H q = H q :=
  Subtype.val_injective.extend_apply H 0 q

/-- The complex space `C^m(Ω;ℂ)` in the slab charts, up to the included time faces. -/
def functionSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (J : Time.Domain) (m : ℕ) (Ω : Set (ℝ × M)) : Submodule ℂ (Ω → ℂ) where
  carrier := {H | RegularOn E J m (zeroExtend H) Ω}
  add_mem' hH hH' := (RegularOn.add hH hH').congr fun q hq => by
    rw [zeroExtend_apply _ ⟨q,hq⟩,zeroExtend_apply _ ⟨q,hq⟩,zeroExtend_apply _ ⟨q,hq⟩]
    rfl
  zero_mem' := fun χ hχ => (contDiffOn_const (c := (0:ℂ))).congr fun z hz =>
    zeroExtend_apply (0 : Ω → ℂ) ⟨_,hz.2⟩
  smul_mem' c H hH := (hH.comp_linear (ContinuousLinearMap.mul ℝ ℂ c)).congr fun q hq => by
    rw [zeroExtend_apply _ ⟨q,hq⟩]
    exact congrArg (c * ·) (zeroExtend_apply H ⟨q,hq⟩).symm

theorem mem_functionSpace {H : ℝ × M → ℂ} :
    Ω.restrict H ∈ functionSpace E J m Ω ↔ RegularOn E J m H Ω :=
  ⟨fun h => h.congr fun q hq => (zeroExtend_apply (Ω.restrict H) ⟨q,hq⟩).symm,
    fun h => h.congr fun q hq => zeroExtend_apply (Ω.restrict H) ⟨q,hq⟩⟩

end Spaces

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ θ' : A} {Ω : Set (ℝ × M)}

/-- **Definition** `st:fm144-1:spatial-operator`. The complex linear map
`𝓑_U : C¹(Ω;ℂ) → C⁰(Ω;ℂ)`. -/
def phaseMap (hθ : θ ∈ O) (hθ' : θ' ∈ O) (hΩ : RelOpen J Ω) (hs : Ω ⊆ domain P θ θ') (l : ℝ) :
    functionSpace E J 1 Ω →ₗ[ℂ] C(Ω,ℂ) where
  toFun H := ⟨fun q => phaseOperator P θ θ' l (zeroExtend H.val) q,
    (phaseOperator_continuous P hθ hθ' hΩ hs H.property le_rfl).restrict⟩
  map_add' H H' := ContinuousMap.ext fun q => by
    refine (phaseOperator_congr P hθ hθ' hΩ hs (RegularOn.add H.property H'.property) le_rfl
      (fun q hq => ?_) q.property).trans
        (phaseOperator_add P hθ hθ' hΩ hs H.property H'.property le_rfl q.property)
    rw [zeroExtend_apply _ ⟨q,hq⟩,zeroExtend_apply _ ⟨q,hq⟩,zeroExtend_apply _ ⟨q,hq⟩]
    rfl
  map_smul' c H := ContinuousMap.ext fun q => by
    refine (phaseOperator_congr P hθ hθ' hΩ hs
      (H.property.comp_linear (ContinuousLinearMap.mul ℝ ℂ c)) le_rfl
      (fun q hq => ?_) q.property).trans
        (phaseOperator_smul P hθ hθ' hΩ hs c H.property le_rfl q.property)
    rw [zeroExtend_apply _ ⟨q,hq⟩]
    exact congrArg (c * ·) (zeroExtend_apply H.val ⟨q,hq⟩).symm

/-- On the restriction of a function `H` on the slab the map has the values `𝓑_U H`. -/
theorem phaseMap_restrict (hθ : θ ∈ O) (hθ' : θ' ∈ O) (hΩ : RelOpen J Ω)
    (hs : Ω ⊆ domain P θ θ') (l : ℝ) {H : ℝ × M → ℂ} (hH : RegularOn E J 1 H Ω) (q : Ω) :
    phaseMap P hθ hθ' hΩ hs l ⟨Ω.restrict H,mem_functionSpace.mpr hH⟩ q =
      phaseOperator P θ θ' l H q :=
  phaseOperator_congr P hθ hθ' hΩ hs hH le_rfl
    (fun _ hq => zeroExtend_apply (Ω.restrict H) ⟨_,hq⟩) q.property

end Curvature.Optical.Canonical
