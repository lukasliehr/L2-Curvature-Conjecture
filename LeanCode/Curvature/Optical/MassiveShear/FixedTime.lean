import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.AngularGeometry.SlabRules
import Curvature.Optical.AngularGeometry.PhaseAmbient

/-!
# Tensors at a fixed time

For `st:a19-massive-shear:commutators`. The derivatives `D_Z`, `d_P` and `D_ω` differentiate in the
slice and in the angle, so at a time `t` they depend on the values at the time `t` alone. A screen
tensor which is smooth in space and angle at one time, a cap included, is the restriction of a
jointly smooth screen tensor. The commutator formulas therefore hold for the tensors at that time.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

section Slice

variable {J : Time.Domain} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ × E → F} {z X : ℝ × E}

/-- The derivative along the slice only sees the values on the slice. -/
theorem fderivWithin_slice (hf : DifferentiableWithinAt ℝ f (side J.carrier E) z)
    (hf' : DifferentiableWithinAt ℝ f' (side J.carrier E) z) (hz : z.1 ∈ J.carrier)
    (h : ∀ y, f (z.1,y) = f' (z.1,y)) (hX : X.1 = 0) :
    fderivWithin ℝ f (side J.carrier E) z X = fderivWithin ℝ f' (side J.carrier E) z X := by
  have hl : HasDerivAt (fun s : ℝ => z + s • X) X 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const X).const_add z
  have hm (s : ℝ) : z + s • X ∈ side J.carrier E := by
    refine ⟨?_,mem_univ _⟩
    change z.1 + s * X.1 ∈ J.carrier
    rwa [hX,mul_zero,add_zero]
  have hc {f : ℝ × E → F} (hf : DifferentiableWithinAt ℝ f (side J.carrier E) z) :
      HasDerivAt (fun s : ℝ => f (z + s • X)) (fderivWithin ℝ f (side J.carrier E) z X) 0 := by
    have h₀ : z + (0:ℝ) • X = z := by simp
    have h₁ : HasFDerivWithinAt f (fderivWithin ℝ f (side J.carrier E) z) (side J.carrier E)
      (z + (0:ℝ) • X) := by rw [h₀]; exact hf.hasFDerivWithinAt
    exact (h₁.comp_hasDerivWithinAt (0:ℝ) hl.hasDerivWithinAt (s := univ)
      (fun s _ => hm s)).hasDerivAt univ_mem
  refine (hc hf).unique ?_
  have he : (fun s : ℝ => f (z + s • X)) = fun s => f' (z + s • X) := funext fun s => by
    have hs : z + s • X = (z.1,(z + s • X).2) :=
      Prod.ext (by change z.1 + s * X.1 = z.1; rw [hX,mul_zero,add_zero]) rfl
    rw [hs]
    exact h _
  rw [he]
  exact hc hf'

end Slice

namespace PositivePhase

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {ψ : OpenPartialHomeomorph A G} {t : ℝ} {x : M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Covariant derivatives along the slice at a time depend on the values at this time. -/
theorem covT_slice {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T)
    (hT' : SmoothTensor J T') (ht : t ∈ J.carrier) (he : ∀ x, T (t,x) = T' (t,x)) {X : ℝ × E}
    (hX : X.1 = 0) [IsManifold 𝓘(ℝ,E) ∞ M] : D.covT (t,x) T X = D.covT (t,x) T' X := by
  let χ := preferred (E := E) (t,x)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas (t,x)
  have hz : coords χ (t,x) ∈ region J χ := point_region (p := (t,x)) ht
  have hd {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T) :
      DifferentiableWithinAt ℝ (repT χ T) (side J.carrier E) (coords χ (t,x)) :=
    (differentiableWithinAt_inter ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)).mp
      (((hT χ hχ) _ hz).differentiableWithinAt (by simp))
  have hv (y : E) : repT χ T ((coords χ (t,x)).1,y) = repT χ T' ((coords χ (t,x)).1,y) :=
    congrArg (pull (frame χ (t,χ.symm y)).inverse) (he (χ.symm y))
  have h₁ := fderivWithin_slice (hd hT) (hd hT') ht hv hX
  have h₂ : repT χ T (coords χ (t,x)) = repT χ T' (coords χ (t,x)) := hv _
  change fderivWithin ℝ (repT χ T) (side J.carrier E) (coords χ (t,x)) X -
    Chart.slotAction (E := ℝ × E) r (D.ΓIn χ (coords χ (t,x)) X) (repT χ T (coords χ (t,x))) = _
  rw [h₁,h₂]
  rfl

variable (ht : t ∈ J.carrier) (hθ : θ ∈ O)
include ht hθ

/-- Tangential projected derivatives at a time depend on the values at this time. -/
theorem DP_slice {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {T₁ T₁' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    (hT : P.Tensor (chart_mem_maximalAtlas θ) θ T T₁)
    (hT' : P.Tensor (chart_mem_maximalAtlas θ) θ T' T₁') (he : ∀ x, T (t,x) = T' (t,x))
    {X : ℝ × E} (hX : X.1 = 0) : P.DP θ T (t,x) X = P.DP θ T' (t,x) X := by
  have hθ' := preferred_angle (G := G) hθ
  exact congrArg (pull (P.proj (t,x) θ)) (covT_slice
    ((hT.bar hθ').regular hθ') ((hT'.bar hθ').regular hθ') ht
    (fun x => congrArg (pull (P.proj (t,x) θ)) (he x)) hX)

/-- The section derivative at a time depends on the values at this time. -/
theorem nabla_slice {T T' : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {T₁ T₁' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    (hT : P.Tensor (chart_mem_maximalAtlas θ) θ T T₁)
    (hT' : P.Tensor (chart_mem_maximalAtlas θ) θ T' T₁') (he : ∀ x, T (t,x) = T' (t,x)) :
    P.nabla θ T (t,x) = P.nabla θ T' (t,x) := by
  ext m
  rw [nabla_apply,nabla_apply]
  refine congrArg (fun S => S (Fin.tail m)) (DP_slice ht hθ hT hT' he ?_)
  exact proj_horizontal (P := P) ht hθ _

/-- The commutator `[D_Z,d_P]F` at a time depends on the values at this time. -/
theorem _root_.Curvature.Optical.MassiveShear.radialCommutator_slice
    {F F' : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) (hF' : P.ScreenField F')
    (he : ∀ x, F (t,x) θ = F' (t,x) θ) :
    MassiveShear.radialCommutator P F (t,x) θ = MassiveShear.radialCommutator P F' (t,x) θ := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθ' := preferred_angle (G := G) hθ
  have h := hF.smooth.comp hψ hθ'
  have h' := hF'.smooth.comp hψ hθ'
  have hr := MassiveShear.comp_radial (P := P) hψ hθ'
  have hz (y : M) : (MassiveShear.radial P θ (t,y)).1 = 0 := by
    change P.b (t,y) θ * 0 = 0
    rw [mul_zero]
  rw [MassiveShear.radialCommutator,MassiveShear.radialCommutator,
    DP_slice ht hθ (h.nabla hθ') (h'.nabla hθ') (fun y => nabla_slice ht hθ h h' he) (hz x),
    nabla_slice ht hθ (h.DP hθ' hr) (h'.DP hθ' hr) fun y => DP_slice ht hθ h h' he (hz y)]

omit ht hθ in
/-- The projected angular derivative depends on the values at the angles of the family. -/
theorem dang_fibre {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    {T T' : A → (ℝ × E) [×r]→L[ℝ] ℝ} {T₁ : (ℝ × E) × G → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hT : P.Fibre p θ T T₁) (he : ∀ θ ∈ O, T θ = T' θ) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    P.dang p T θ ϑ = P.dang p T' θ ϑ := by
  have hT' : P.Fibre p θ T' T₁ := ⟨hT.smooth,fun θ' hθ' =>
    (he θ' hθ'.2).symm.trans (hT.value θ' hθ')⟩
  rw [hT.dang ϑ hp hθ,hT'.dang ϑ hp hθ]

/-- The commutator `[D_ω,d_P]F` at a time depends on the values at this time. -/
theorem _root_.Curvature.Optical.MassiveShear.angularCommutator_slice
    {F F' : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) (hF' : P.ScreenField F')
    (he : ∀ x, ∀ θ ∈ O, F (t,x) θ = F' (t,x) θ) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    MassiveShear.angularCommutator P F (t,x) θ ϑ =
      MassiveShear.angularCommutator P F' (t,x) θ ϑ := by
  have hθ' := preferred_angle (G := G) hθ
  have h (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) :=
    hF.smooth.comp (chart_mem_maximalAtlas θ) hθ'
  have h' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) :=
    hF'.smooth.comp (chart_mem_maximalAtlas θ) hθ'
  have h₁ := Fibre.of_tensor (p := (t,x)) (T := fun p θ' => P.nabla θ' (fun p' => F p' θ') p)
    (fun θ' hθ' => (h θ' hθ').nabla hθ') ht hθ
  have h₂ := Tensor.dang (T := F) h hθ' ϑ
  have h₂' := Tensor.dang (T := F') h' hθ' ϑ
  rw [MassiveShear.angularCommutator,MassiveShear.angularCommutator,
    dang_fibre (p := (t,x)) ht hθ h₁ (fun θ' hθ' => nabla_slice ht hθ'
      (hF.smooth.comp (chart_mem_maximalAtlas θ') (preferred_angle hθ'))
      (hF'.smooth.comp (chart_mem_maximalAtlas θ') (preferred_angle hθ')) fun y => he y θ' hθ') ϑ,
    nabla_slice ht hθ h₂ h₂' fun y => dang_fibre (p := (t,y)) ht hθ
      (hF.smooth.fibre (p := (t,y)) ht hθ) (he y) ϑ]

/-! ### Tensors which are given at one time -/

omit ht hθ

/-- The extension of a tensor field on one slice which is constant in time before the projection. -/
def still (P : PositivePhase D G O) (F₀ : M → A → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) (θ : A) :
    (ℝ × E) [×r]→L[ℝ] ℝ := pull (P.proj p θ) (F₀ p.2 θ)

/-- A covariant screen tensor at the time `t`, jointly smooth in space and angle. -/
structure SliceField (P : PositivePhase D G O) (t : ℝ) (F₀ : M → A → (ℝ × E) [×r]→L[ℝ] ℝ) :
    Prop where
  smooth : ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A,
    ContDiffOn ℝ ∞ (fun q : E × G => pull (frame χ (t,χ.symm q.1)).inverse
      (F₀ (χ.symm q.1) (ψ.symm q.2))) (χ.target ×ˢ (ψ.target ∩ ψ.symm ⁻¹' O))
  screen : ∀ x, ∀ θ ∈ O, pull (P.proj (t,x) θ) (F₀ x θ) = F₀ x θ

namespace SliceField

variable {F₀ : M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (h : P.SliceField t F₀)
include h

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The extension agrees with the tensor at its time. -/
theorem value (x : M) (hθ : θ ∈ O) : P.still F₀ (t,x) θ = F₀ x θ := h.screen x θ hθ

/-- The extension is a jointly smooth screen tensor on the slab. -/
theorem field : P.ScreenField (P.still F₀) where
  smooth := by
    have hj : P.JointTensor (fun p θ => F₀ p.2 θ) := fun χ hχ ψ hψ => by
      have hm : ContDiff ℝ ∞ (fun q : (ℝ × E) × G => (q.1.2,q.2)) :=
        contDiff_fst.snd.prodMk contDiff_snd
      exact (h.smooth χ hχ ψ hψ).comp hm.contDiffOn fun q hq =>
        ⟨(mem_patchK.mp hq.1).2,hq.2⟩
    exact .of fun _ hψ => ⟨_,fun _ hθ => (hj.comp hψ hθ).bar hθ⟩
  screen p hp θ hθ := ContinuousMultilinearMap.ext fun m =>
    congrArg (F₀ p.2 θ) (funext fun i => (P.laws hp hθ).proj_proj (m i))

end SliceField

end PositivePhase
end Curvature.Optical.AngularGeometry
