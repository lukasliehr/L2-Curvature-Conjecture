import Curvature.Optical.NormalizedPhase.AngleInverse

/-!
# Phase charts at a fixed angle

For `st:fd031-1:phase-transport` and `st:fd031-1:phase-charts`. In a chart of the sphere the
angular differential at a fixed angle is the coordinate differential composed with a constant
linear map. Hence `(t,x) ↦ Ψ_t(x)` has smooth local extensions at the caps for every jointly
smooth family. Left inverses of smooth maps in finite dimension are two-sided.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space ChartPlane planeAt)
open Dispersive (angularD)
open Initial.Coercivity (radial)
open Parabolic (spatialDeriv)
open Slab (side Germ)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

/-- A smooth left inverse of a smooth map of a finite-dimensional space is also a right
inverse. The image is open by the inverse function theorem and closed as an equalizer. -/
theorem right_of_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F G : E → E} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (h : ∀ x, G (F x) = x) (x : E) : F (G x) = x := by
  have hi (y : E) : Function.Injective (fderiv ℝ F y) := by
    have hc := (hG.differentiable (by simp) (F y)).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt
    have he := hc.unique ((hasFDerivAt_id y).congr_of_eventuallyEq (.of_forall h))
    exact Function.LeftInverse.injective (g := fderiv ℝ G (F y)) fun v => DFunLike.congr_fun he v
  have ho : IsOpen (range F) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨y,rfl⟩
    let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F y).toLinearMap (hi y)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt F (e : E →L[ℝ] E) y :=
      (hF.contDiffAt.hasStrictFDerivAt (by simp))
    rw [← hs.map_nhds_eq_of_equiv]
    exact range_mem_map
  have hc : IsClosed (range F) := by
    have he : range F = {z | F (G z) = z} := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        exact congrArg F (h y)
      · exact fun hz => ⟨G z,hz⟩
    rw [he]
    exact isClosed_eq (hF.continuous.comp hG.continuous) continuous_id
  obtain ⟨y,rfl⟩ : x ∈ range F :=
    (show IsClopen (range F) from ⟨hc,ho⟩).eq_univ (range_nonempty F) ▸ mem_univ x
  exact congrArg F (h y)

/-- The diffeomorphism given by smooth inverse maps. -/
def diffeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {g : F → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : E ≃ₘ[ℝ] F where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr
  contMDiff_toFun := hf.contMDiff
  contMDiff_invFun := hg.contMDiff

namespace NormalData

variable {I : Set ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A jointly smooth family in the spatial coordinates and a chart of the sphere. -/
theorem angle_chart {u : ℝ × Space × Sphere → V} (h : Slab.SmoothParam Model I u) (w : Sphere)
    {t : ℝ} (ht : t ∈ I) (x : Space) :
    Germ I (fun z : ℝ × Model => u (z.1,z.2.1,(chartAt ChartPlane w).symm z.2.2))
      (t,x,chartAt ChartPlane w w) :=
  Slab.product_iff.mp h _ (chart_mem_maximalAtlas x) _ (chart_mem_maximalAtlas w) t ht x
    (mem_chart_source _ _) w (mem_chart_source _ _)

/-- The tangent vector of a chart as a linear function on the tangent plane. -/
def chartTangent (w : Sphere) : planeAt w →L[ℝ] Model :=
  (ContinuousLinearMap.inr ℝ Space ChartPlane).comp
    ((fderiv ℝ (chartAt ChartPlane w ∘ radial) w.val).comp (planeAt w).subtypeL)

theorem chartTangent_apply (w : Sphere) (v : planeAt w) :
    chartTangent w v = (0,NormalizedPhase.chartVelocity (chartAt ChartPlane w) w v.val) := rfl

/-- The angular derivative of a jointly smooth family in chart coordinates. -/
theorem angularD_family {u : ℝ × Space × Sphere → V} (h : Slab.SmoothParam Model I u)
    (w : Sphere) {t : ℝ} (ht : t ∈ I) (x : Space) :
    angularD (fun ν => u (t,x,ν)) w =
      (spatialDeriv (fun z : ℝ × Model => u (z.1,z.2.1,(chartAt ChartPlane w).symm z.2.2))
        (t,x,chartAt ChartPlane w w)).comp (chartTangent w) := by
  let ξ := chartAt ChartPlane w
  let a := fun z : ℝ × Model => u (z.1,z.2.1,ξ.symm z.2.2)
  have hd : HasFDerivAt (fun y : Model => a (t,y)) (spatialDeriv a (t,x,ξ w)) (x,ξ w) :=
    ((Exterior.ScaledPhase.germ_spatial ht (angle_chart h w ht x)).differentiableAt
      (by simp)).hasFDerivAt
  have hc : HasFDerivAt ((fun ν => u (t,x,ν)) ∘ ξ.symm)
      ((spatialDeriv a (t,x,ξ w)).comp (.inr ℝ Space ChartPlane)) (ξ w) :=
    hd.comp (ξ w) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (ξ w))
  ext1 v
  rw [NormalizedPhase.angularD_chart (chart_mem_maximalAtlas w) (mem_chart_source _ _)
    hc.differentiableAt v,hc.fderiv]
  rfl

/-- The identity from the product norm to the round dual product norm is smooth. -/
theorem toPhase_smooth (w : Sphere) :
    ContDiff ℝ ∞ (fun p : ℝ × (planeAt w →L[ℝ] ℝ) => (WithLp.toLp 2 p : PhaseSpace w)) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ × (planeAt w →L[ℝ] ℝ)) (F := PhaseSpace w)
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (planeAt w →L[ℝ] ℝ)).symm.toContinuousLinearMap

/-- At a fixed angle the phase charts are smooth in time and space, up to the caps. -/
theorem Ψ_smooth {u : Family} (h : Slab.SmoothParam Model I u) (w : Sphere) :
    Slab.Smooth I (fun p : Event => Ψ u p.1 w p.2) := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  let ξ := chartAt ChartPlane w
  let a := fun z : ℝ × Model => u (z.1,z.2.1,ξ.symm z.2.2)
  let b := fun p : Event => ((p.1,p.2,ξ w) : ℝ × Model)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hs : Germ I (fun p : Event => spatialDeriv a (b p)) (t,x) :=
    Exterior.ScaledPhase.reindex (x := (t,x)) hb (I := I) (J := I)
      (fun _ hz => ⟨hz.1,mem_univ _⟩) (angle_chart h w ht x).spatial
  have hu := fixed_angle h w (t,x) ⟨ht,mem_univ _⟩
  let c := fun p : ℝ × (Model →L[ℝ] ℝ) =>
    (WithLp.toLp 2 (p.1,p.2.comp (chartTangent w)) : PhaseSpace w)
  have hc : ContDiff ℝ ∞ c :=
    (toPhase_smooth w).comp (contDiff_fst.prodMk (contDiff_snd.clm_comp contDiff_const))
  refine ((Exterior.ScaledPhase.germ_pair hu hs).postcomp ⟨ht,mem_univ _⟩ isOpen_univ
    (mem_univ _) hc.contDiffOn).congr ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact congrArg (fun q => (WithLp.toLp 2 (u (p.1,p.2,w),q) : PhaseSpace w))
    (angularD_family h w hp.1 p.2).symm

/-- The spatial differential of the scalar part of a phase chart. -/
theorem momentum_apply (u : Family) (t : ℝ) (x : Space) (w : Sphere) (v : Space) :
    ⟪momentum u t x w,v⟫ = fderiv ℝ (fun y => u (t,y,w)) x v := column_apply _ _

end NormalData
end Curvature.Optical
