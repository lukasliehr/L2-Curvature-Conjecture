import Curvature.Optical.MassiveShear.Differentiation.Squares
import Curvature.Optical.MassiveShear.FaceConnection

/-!
# Projected derivatives as Cartesian arrays

For `st:a19-massive-shear:differentiation`. In the Cartesian coordinates of the slices the projected
derivative of a screen tensor along the slice is the projection of `∂T-Γ·T` with the Christoffel
coefficients of the slice metric, and the projected angular derivative is the projection of the
angular derivative at a fixed position. The projection and the Christoffel coefficients are symbols,
so these derivatives act on moderate arrays and on symbols.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry.PositivePhase (pullL)
open _root_.Curvature.Chart (slotAction slotAction_apply)
open Heat.Parameter (Time)
open PhaseSlab (Γ_slice)
open Slab (side)
open Sharp (X)

section Multilinear

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {B : Box} {s : ℝ}

/-- Multilinear arrays on arrays of order zero. -/
theorem Symbol.multilinear {r : ℕ} {M : ℝ × Space × X → G [×r]→L[ℝ] H}
    (hM : Symbol B s M) {a : Fin r → ℝ × Space × X → G} (ha : ∀ i, Symbol B 0 (a i)) :
    Symbol B s fun z => M z fun i => a i z := by
  induction r with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ G H).toContinuousLinearEquiv.toContinuousLinearMap
    refine (hM.post e).congr fun z _ => ?_
    exact congrArg (M z) (funext fun i => i.elim0)
  | succ r ih =>
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => G)
      H).toContinuousLinearEquiv.toContinuousLinearMap
    refine (ih (((hM.post e).clm_apply (ha 0)).cast (by ring)) fun i => ha i.succ).congr
      fun z _ => ?_
    exact congrArg (M z) (Fin.cons_self_tail fun i => a i z).symm

/-- The pullback by an array of order zero. -/
theorem Symbol.pullback_order {r : ℕ} {A : ℝ × Space × X → G →L[ℝ] G}
    (hA : Symbol B 0 A) : Symbol B 0 fun z =>
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ => A z :
        (G [×r]→L[ℝ] H) →L[ℝ] G [×r]→L[ℝ] H) :=
  Symbol.multilinear (Symbol.constant
    (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin r => G)
      (fun _ : Fin r => G) H)) fun _ => hA

end Multilinear

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- An endomorphism of the slice as an endomorphism of the spacetime vectors. -/
def slotL : (Space →L[ℝ] Space) →L[ℝ] (ℝ × Space) →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.compL ℝ (ℝ × Space) Space (ℝ × Space) (.inr ℝ ℝ Space)).comp
    ((ContinuousLinearMap.compL ℝ (ℝ × Space) Space Space).flip (.snd ℝ ℝ Space))

theorem slotL_apply (A : Space →L[ℝ] Space) (Y : ℝ × Space) : slotL A Y = (0,A Y.2) := rfl

/-- The screen projection of spacetime vectors as an array. -/
def slotProj (z : ℝ × Space × X) : (ℝ × Space) →L[ℝ] ℝ × Space := slotL (G.projA P z)

/-- The slice connection on spacetime vectors. -/
def slotΓ (z : ℝ × Space × X) : Space →L[ℝ] (ℝ × Space) →L[ℝ] ℝ × Space :=
  slotL.comp (G.christoffelA z)

/-- The projected derivative of an array along the slice. -/
def dpA {r : ℕ} (f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × Space × X) :
    Space →L[ℝ] (ℝ × Space) [×r]→L[ℝ] ℝ :=
  (pullL (G.slotProj P z)).comp
    (sx f z - ((slotAction (E := ℝ × Space) r).flip (f z)).comp (G.slotΓ z))

/-- The projected angular derivative of an array. -/
def daA {r : ℕ} (ζ : X) (f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × Space × X) :
    (ℝ × Space) [×r]→L[ℝ] ℝ := pullL (G.slotProj P z) (sθ f z ζ)

variable {G}

theorem slotProj_eq {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (ϑ : X) :
    G.phase.proj (t,x) (P.ang ϑ) = G.slotProj P (t,x,ϑ) := by
  have hn : G.slab.n (t,x) ≠ 0 := (G.slab.positive t ht x).ne'
  have h₁ : G.phase.proj (t,x) (P.ang ϑ) (G.slab.T (t,x)) = 0 :=
    (G.phase.laws (p := (t,x)) ht (mem_univ _)).proj_T
  refine ContinuousLinearMap.ext fun w => ?_
  have h₂ : w = (w.1 * G.slab.n (t,x)) • G.slab.T (t,x) + (0,w.2) := by
    refine Prod.ext ?_ ?_
    · change w.1 = w.1 * G.slab.n (t,x) * (G.slab.n (t,x))⁻¹ + 0
      field_simp
      ring
    · change w.2 = (w.1 * G.slab.n (t,x)) • (0 : Space) + w.2
      rw [smul_zero,zero_add]
  conv_lhs => rw [h₂,map_add,map_smul,h₁,smul_zero,zero_add]
  exact proj_space P (t,x,ϑ) w.2

section Formulas

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    {f : ℝ × Space × X → (ℝ × Space) [×r]→L[ℝ] ℝ} {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} {ϑ : X}
include ht

/-- The slice components of the connection of the slab. -/
theorem conn_slice (w v : Space) :
    (G.slab.ΓIn (chartAt Space x) (t,x) (0,w) (0,v)).2 = G.christoffelA (t,x,ϑ) w v := by
  have h₁ := Γ_slice G.slab (χ := chartAt Space x) (IsManifold.chart_mem_maximalAtlas x)
    (z := (t,x)) ⟨ht,mem_univ _⟩ w v
  have h₂ : Atlas.coefficients (chartAt Space x) (G.slab.h t) = G.metric t :=
    funext fun y => AngularGeometry.NormalSlab.coefficients_self (G.slab.h t) x y
  rwa [h₂] at h₁

/-- The projected derivative of a screen tensor along the slice. -/
theorem DP_array (hT : G.phase.ScreenTensor (P.ang ϑ) T) (he : ∀ y, T (t,y) = f (t,y,ϑ))
    (hd : DifferentiableAt ℝ (fun q => f (t,q)) (x,ϑ)) (w : Space) :
    G.phase.DP (P.ang ϑ) T (t,x) (0,w) = G.dpA P f (t,x,ϑ) w := by
  have hp := G.slotProj_eq P ht x ϑ
  have hl := G.phase.laws (p := (t,x)) ht (mem_univ (P.ang ϑ))
  have h₁ : HasFDerivAt (fun y => T (t,y)) (sx f (t,x,ϑ)) x := by
    rw [funext he]
    exact HasFDerivAt.comp (g := fun q => f (t,q)) (f := fun y => (y,ϑ)) x hd.hasFDerivAt
      (hasFDerivAt_prodMk_left x ϑ)
  have h₂ : fderivWithin ℝ T (side (Time.Domain.closedInterval G.pos).carrier Space) (t,x) (0,w) =
      sx f (t,x,ϑ) w := by
    have h₃ := ((Face.tensor_smooth hT (t,x) ⟨ht,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
    have h₄ : HasFDerivAt (fun y => T (t,y))
        ((fderivWithin ℝ T (side (Icc 0 S) Space) (t,x)).comp (.inr ℝ ℝ Space)) x :=
      hasFDerivWithinAt_univ.mp (h₃.comp (f := fun y => (t,y)) (s := univ) x
        (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ => ⟨ht,mem_univ _⟩)
    exact DFunLike.congr_fun (h₄.unique h₁) w
  have hq (Y : ℝ × Space) : G.slotProj P (t,x,ϑ) (G.slotProj P (t,x,ϑ) Y) =
      G.slotProj P (t,x,ϑ) Y := by
    rw [← hp]
    exact hl.proj_proj Y
  have h₃ (Y : ℝ × Space) (i : Fin r) (m : Fin r → ℝ × Space) :
      T (t,x) (Function.update (fun j => G.slotProj P (t,x,ϑ) (m j)) i Y) =
        T (t,x) (Function.update (fun j => G.slotProj P (t,x,ϑ) (m j)) i
          (G.slotProj P (t,x,ϑ) Y)) := by
    have h₄ (k : Fin r → ℝ × Space) : T (t,x) k =
        T (t,x) fun j => G.slotProj P (t,x,ϑ) (k j) := by
      conv_lhs => rw [← hT.screen (t,x) ht,hp]
      rfl
    rw [h₄]
    refine congrArg (T (t,x)) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj,hq]
  ext m
  rw [AngularGeometry.PositivePhase.DP,AngularGeometry.pull_apply,
    G.slab.covT_congr (p := (t,x)) hT.screen ht,covT_space,h₂,hp]
  change _ = (sx f (t,x,ϑ) w - slotAction (E := ℝ × Space) r (G.slotΓ (t,x,ϑ) w) (f (t,x,ϑ)))
    fun i => G.slotProj P (t,x,ϑ) (m i)
  rw [sub_apply,slotAction_apply,← he]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h₃,h₃ (G.slotΓ (t,x,ϑ) w _)]
  refine congrArg (fun Y => T (t,x) (Function.update _ i Y)) ?_
  change ((0:ℝ),G.projA P (t,x,ϑ) (G.slab.ΓIn (chartAt Space x) (t,x) (0,w)
    (0,G.projA P (t,x,ϑ) (m i).2)).2) = (0,G.projA P (t,x,ϑ) (G.christoffelA (t,x,ϑ) w
      (G.projA P (t,x,ϑ) (m i).2)))
  rw [G.conn_slice ht]

/-- The projected angular derivative of a family of screen tensors at a point. -/
theorem dang_array {F : Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ} (hϑ : ϑ ∈ P.W)
    (hF : ∀ θ, AngularGeometry.pull (G.phase.proj (t,x) θ) (F θ) = F θ)
    (he : ∀ᶠ ξ in 𝓝 ϑ, F (P.ang ξ) = f (t,x,ξ))
    (hd : DifferentiableAt ℝ (fun q => f (t,q)) (x,ϑ))
    (ν : TangentSpace 𝓘(ℝ,X) (P.ang ϑ)) :
    G.phase.dang (t,x) F (P.ang ϑ) ν =
      G.daA P ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) P.ψ (P.ang ϑ) : X →L[ℝ] X) ν) f (t,x,ϑ) := by
  have hs : P.ang ϑ ∈ P.ψ.source := P.ang_mem hϑ
  have h₀ : P.ψ (P.ang ϑ) = ϑ := P.ψ_ang hϑ
  have h₁ : HasFDerivAt (fun ξ => f (t,x,ξ)) (sθ f (t,x,ϑ)) ϑ :=
    HasFDerivAt.comp (g := fun q => f (t,q)) (f := fun ξ => (x,ξ)) ϑ hd.hasFDerivAt
      (hasFDerivAt_prodMk_right x ϑ)
  have h₂ : F =ᶠ[𝓝 (P.ang ϑ)] (fun ξ => f (t,x,ξ)) ∘ P.ψ := by
    have h₃ : Tendsto P.ψ (𝓝 (P.ang ϑ)) (𝓝 ϑ) := by
      have h₄ := P.ψ.continuousAt hs
      rwa [ContinuousAt,h₀] at h₄
    filter_upwards [h₃.eventually he,P.ψ.open_source.mem_nhds hs] with θ h₄ h₅
    rw [Function.comp_apply,← h₄]
    exact congrArg F (P.ψ.left_inv h₅).symm
  have h₃ : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) P.ψ (P.ang ϑ) :=
    (contMDiffAt_of_mem_maximalAtlas P.atlas hs).mdifferentiableAt (by simp)
  have h₄ : HasMFDerivAt 𝓘(ℝ,X) 𝓘(ℝ,(ℝ × Space) [×r]→L[ℝ] ℝ) F (P.ang ϑ)
      ((sθ f (t,x,ϑ)).comp (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) P.ψ (P.ang ϑ) : X →L[ℝ] X)) := by
    refine HasMFDerivAt.congr_of_eventuallyEq ?_ h₂
    refine HasMFDerivAt.comp (P.ang ϑ) ?_ h₃.hasMFDerivAt
    rw [h₀]
    exact h₁.hasMFDerivAt
  rw [AngularGeometry.PositivePhase.dang,G.slotProj_eq P ht]
  refine congrArg (AngularGeometry.pull (G.slotProj P (t,x,ϑ))) ?_
  rw [funext hF,AngularGeometry.angular]
  exact DFunLike.congr_fun h₄.mfderiv ν

end Formulas

section Orders

variable (h : G.Exterior) (hc : G.Coordinates) {r : ℕ}
include h hc

theorem Exterior.slotProj_zero : Symbol (G.box P.toWindow) 0 (G.slotProj P) :=
  (h.projA_zero P hc).post slotL

omit hc in
theorem Exterior.slotΓ_order : Symbol (G.box P.toWindow) (3/2) G.slotΓ :=
  ((Symbol.constant slotL).clm_comp (h.christoffel P.toWindow)).cast (zero_add _).symm

theorem Exterior.pull_order : Symbol (G.box P.toWindow) 0 fun z =>
    (pullL (G.slotProj P z) : ((ℝ × Space) [×r]→L[ℝ] ℝ) →L[ℝ] (ℝ × Space) [×r]→L[ℝ] ℝ) :=
  Symbol.pullback_order (h.slotProj_zero P hc)

end Orders

end Geometry

end Curvature.Optical.MassiveShear
