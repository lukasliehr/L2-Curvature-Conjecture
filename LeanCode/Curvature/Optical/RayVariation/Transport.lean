import Curvature.Optical.NormalRays
import Curvature.Optical.RayVariation.Chart
import Curvature.Optical.RayVariation.FirstIntegral

/-!
# Transport of a phase and of its angular differential

Lemma `st:fd031-1:phase-transport`. The phase equals the seed along every ray by the Euler
identity. Differentiate this identity in the angle. The first integral in the angular labels
removes the derivative of the ray, since the initial position does not depend on the angle.
The chart identity gives a smooth left inverse of the ray projection, which is two-sided.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space ChartPlane planeAt)
open Dispersive (angularD)
open Parabolic (spatialDeriv)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

/-- The derivative of a slab function along a curve, one-sided at the caps. -/
theorem Slab.Smooth.chain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} (hu : UniqueDiffOn ℝ I)
    {f : ℝ × E → F} (hf : Slab.Smooth I f) {t : ℝ} (ht : t ∈ I) {X : ℝ → E} {X' : E}
    (hX : HasDerivWithinAt X X' I t) :
    HasDerivWithinAt (fun s => f (s,X s))
      (derivWithin (fun s => f (s,X t)) I t + spatialDeriv f (t,X t) X') I t := by
  have hp : (t,X t) ∈ Slab.side I E := ⟨ht,mem_univ _⟩
  have hd := (hf.smooth.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  have h₁ := (hd.comp_hasDerivWithinAt (f := fun s => (s,X t)) (s := I) t
    ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I (X t)))
    fun _ hs => ⟨hs,mem_univ _⟩).derivWithin (hu t ht)
  have h₂ := (hasFDerivWithinAt_univ.mp (hd.comp (f := fun y => (t,y)) (s := univ) (X t)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (X t)).hasFDerivWithinAt
    fun _ _ => ⟨ht,mem_univ _⟩)).fderiv
  refine (hd.comp_hasDerivWithinAt (f := fun s => (s,X s)) (s := I) t
    ((hasDerivWithinAt_id t I).prodMk hX) fun _ hs => ⟨hs,mem_univ _⟩).congr_deriv ?_
  have he : ((1:ℝ),X') = (1,0) + (0,X') := by simp
  rw [he,map_add]
  exact congrArg₂ (· + ·) h₁.symm (DFunLike.congr_fun h₂ _).symm

namespace NormalData

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family}

namespace Rays

variable (R : D.Rays σ) {t : ℝ} (ht : t ∈ Icc 0 B.L) (y : Space) (w : Sphere)
include ht

/-- The derivative of the ray in the angle is orthogonal to the momentum, in a chart. -/
theorem angular_integral (v : ChartPlane) :
    ⟪R.P (t,y,w),spatialDeriv (fun z : ℝ × Model =>
      R.F (z.1,z.2.1,(chartAt ChartPlane w).symm z.2.2))
        (t,y,chartAt ChartPlane w w) (0,v)⟫ = 0 := by
  let ξ := chartAt ChartPlane w
  have hs : ξ.symm (ξ w) = w := ξ.left_inv (mem_chart_source _ _)
  have h := D.label_integral σ (X := fun z : ℝ × Model => R.F (z.1,z.2.1,ξ.symm z.2.2))
    (Q := fun z : ℝ × Model => R.P (z.1,z.2.1,ξ.symm z.2.2)) (z := (y,ξ w))
    (fun s hs => angle_chart R.smoothF w hs y) (fun s hs => angle_chart R.smoothP w hs y)
    (fun s hs => R.nonzero s hs _ _)
    (fun s hs => .of_forall fun x => R.position s hs x.1 (ξ.symm x.2))
    (fun s hs => .of_forall fun x => R.momentum s hs x.1 (ξ.symm x.2)) ht (0,v)
  have h₀ : spatialDeriv (fun z : ℝ × Model => R.F (z.1,z.2.1,ξ.symm z.2.2)) (0,y,ξ w) =
      ContinuousLinearMap.fst ℝ Space ChartPlane := by
    unfold spatialDeriv
    rw [show (fun x : Model => R.F (0,x.1,ξ.symm x.2)) = Prod.fst from
      funext fun _ => R.initialF _ _]
    exact fderiv_fst
  rw [h₀] at h
  dsimp only at h
  rw [hs] at h
  exact h.trans (inner_zero_right _)

end Rays

namespace Phase

variable (hu : D.Phase σ I u) (R : D.Rays σ) {t : ℝ} (ht : t ∈ I) (y : Space) (w : Sphere)
include hu ht

/-- The phase is constant along the rays of its seed. -/
theorem scalar_transport : u (t,R.F (t,y,w),w) = signed D.a σ (y,w) := by
  have hI := hu.window
  have h := constant_on hI.interval (f := fun s => u (s,R.F (s,y,w),w)) (fun s hs => ?_)
    hI.start ht
  · refine h.trans ?_
    rw [R.initialF]
    exact congrFun hu.initial (y,w)
  · have hs' := hI.subset hs
    have hd := (fixed_angle hu.smooth w).chain hI.unique hs
      ((R.position s hs' y w).mono hI.subset)
    refine hd.congr_deriv ?_
    have h₁ := (hu.equation s hs (R.F (s,y,w)) w).derivWithin (hI.unique s hs)
    have h₂ := momentum_apply u s (R.F (s,y,w)) w (-D.Hp σ s (R.F (s,y,w)) (R.P (s,y,w)))
    rw [hu.ray_momentum R hs y w] at h₁ h₂
    refine (congrArg₂ (· + ·) h₁ h₂.symm).trans ?_
    rw [inner_neg_right,D.momentum_Hp σ hs' _ (R.nonzero s hs' y w)]
    exact add_neg_cancel _

/-- The angular differential of the phase is constant along the rays of its seed. -/
theorem angular_transport :
    angular (slice u t) w (R.F (t,y,w)) = angular (signed D.a σ) w y := by
  let ξ := chartAt ChartPlane w
  let a := fun z : ℝ × Model => u (z.1,z.2.1,ξ.symm z.2.2)
  let X := fun z : ℝ × Model => R.F (z.1,z.2.1,ξ.symm z.2.2)
  have hs : ξ.symm (ξ w) = w := ξ.left_inv (mem_chart_source _ _)
  have ht' := hu.window.subset ht
  have hx : X (t,y,ξ w) = R.F (t,y,w) := congrArg (fun v => R.F (t,y,v)) hs
  have hX : HasFDerivAt (fun v : ChartPlane => X (t,y,v))
      ((spatialDeriv X (t,y,ξ w)).comp (.inr ℝ Space ChartPlane)) (ξ w) :=
    ((Exterior.ScaledPhase.germ_spatial ht' (angle_chart R.smoothF w ht' y)).differentiableAt
      (by simp)).hasFDerivAt.comp (ξ w) (hasFDerivAt_prodMk_right (𝕜 := ℝ) y (ξ w))
  have ha : HasFDerivAt (fun z : Model => a (t,z)) (spatialDeriv a (t,R.F (t,y,w),ξ w))
      (X (t,y,ξ w),ξ w) := by
    rw [hx]
    exact ((Exterior.ScaledPhase.germ_spatial ht
      (angle_chart hu.smooth w ht (R.F (t,y,w)))).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (signed D.a σ ∘ fun v => (y,ξ.symm v))
      ((spatialDeriv a (t,R.F (t,y,w),ξ w)).comp
        (((spatialDeriv X (t,y,ξ w)).comp (.inr ℝ Space ChartPlane)).prod (.id ℝ ChartPlane)))
      (ξ w) :=
    (ha.comp (ξ w) (f := fun v => (X (t,y,v),v))
      (hX.prodMk (hasFDerivAt_id (𝕜 := ℝ) (ξ w)))).congr_of_eventuallyEq
      (.of_forall fun v => (hu.scalar_transport R ht y (ξ.symm v)).symm)
  have hp (v : Space) : spatialDeriv a (t,R.F (t,y,w),ξ w) (v,0) = ⟪R.P (t,y,w),v⟫ := by
    have hd : HasFDerivAt (fun x => a (t,x,ξ w))
        ((spatialDeriv a (t,R.F (t,y,w),ξ w)).comp (.inl ℝ Space ChartPlane)) (R.F (t,y,w)) :=
      ((Exterior.ScaledPhase.germ_spatial ht
        (angle_chart hu.smooth w ht (R.F (t,y,w)))).differentiableAt (by simp)).hasFDerivAt.comp
        (R.F (t,y,w)) (f := fun x => (x,ξ w))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (R.F (t,y,w)) (ξ w))
    have he : (fun x => a (t,x,ξ w)) = fun x => u (t,x,w) :=
      funext fun x => congrArg (fun v => u (t,x,v)) hs
    rw [he] at hd
    rw [← hu.ray_momentum R ht y w,momentum_apply,hd.fderiv]
    rfl
  ext1 v
  change angularD (fun ν => u (t,R.F (t,y,w),ν)) w v = angularD (fun ν => signed D.a σ (y,ν)) w v
  rw [angularD_family hu.smooth w ht,NormalizedPhase.angularD_chart (chart_mem_maximalAtlas w)
    (mem_chart_source _ _) (f := fun ν => signed D.a σ (y,ν)) hc.differentiableAt v]
  let q := NormalizedPhase.chartVelocity ξ w v.val
  have hq : (spatialDeriv X (t,y,ξ w) (0,q),q) =
      (spatialDeriv X (t,y,ξ w) (0,q),0) + ((0:Space),q) := by
    simp
  refine Eq.trans ?_ (DFunLike.congr_fun hc.fderiv q).symm
  change spatialDeriv a (t,R.F (t,y,w),ξ w) (0,q) =
    spatialDeriv a (t,R.F (t,y,w),ξ w) (spatialDeriv X (t,y,ξ w) (0,q),q)
  rw [hq,map_add,hp,R.angular_integral ht' y w q,zero_add]

/-- Lemma `st:fd031-1:phase-transport`, the chart identity `Ψ_t ∘ F_t = Φ_σ`. -/
theorem transport : Ψ u t w (R.F (t,y,w)) = Φ D.a σ w y := by
  have h₁ := hu.scalar_transport R ht y w
  have h₂ := hu.angular_transport R ht y w
  exact congrArg (WithLp.toLp 2) (Prod.ext h₁ h₂)

end Phase
end NormalData
end Curvature.Optical
