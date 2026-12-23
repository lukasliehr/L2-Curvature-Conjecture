import Curvature.Optical.HessianProjection.LocalFunctions

/-!
# Smoothness of the slice divergence and of slab derivatives

For `st:fm144-1:spatial-operator` and `st:PIV-B2:coefficients`. Derivatives of smooth functions
along smooth fields, the slice divergence `div_ΣX` and `Div₄X` of a smooth spatial field are smooth
up to the included time faces.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Atlas (vectorCoords vectorCoords_apply)
open ClosedData (coords)
open Slab (side coord)
open Chart (Form Lin traceL traceL_apply traceL_eq_sum traceL_eq_of_intertwines)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : NormalSlab J E M)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [NormedSpace ℝ F] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [ChartedSpace E M] in
private theorem region_eq (χ : OpenPartialHomeomorph M E) :
    region J χ = side J.carrier E ∩ univ ×ˢ χ.target := rfl

include D in
/-- Derivatives of smooth functions along smooth fields are smooth. -/
theorem smooth_diff {f : ℝ × M → F} {Y : ℝ × M → ℝ × E} (hf : SmoothFunction J E f)
    (hY : SmoothVector J Y) : SmoothFunction J E fun q => diff J f q (Y q) := fun χ hχ => by
  have hu : UniqueDiffOn ℝ (region J χ) := fun z hz =>
    (side_unique J E z hz.1).inter ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)
  have h₁ : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (coord χ f) (region J χ) z (rep χ Y z))
      (region J χ) := ((hf χ hχ).fderivWithin hu (by simp)).clm_apply (hY χ hχ)
  refine h₁.congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  rw [coord_apply hx,D.diff_chart hf hχ hp hx,rep_coords hx,region_eq,
    fderivWithin_inter ((isOpen_univ.prod χ.open_target).mem_nhds hz.2)]

variable {D} {X : ℝ × M → E} (hX : SmoothVector J fun q => ((0:ℝ),X q))
include hX

/-- `div_ΣX` is smooth up to the included time faces. -/
theorem smooth_sliceDiv : SmoothFunction J E (sliceDiv D X) := fun χ hχ => by
  let b := finBasis ℝ E
  have h : ContDiffOn ℝ ∞ (fun z => ∑ i, (b.coord i).toContinuousLinearMap
      (D.covIn χ (rep χ fun q => ((0:ℝ),X q)) z ((0:ℝ),b i)).2) (region J χ) :=
    ContDiffOn.sum fun i _ => (ContinuousLinearMap.contDiff _).comp_contDiffOn
      (smooth_covIn (D := D) hχ (hX χ hχ) contDiffOn_const).snd
  refine h.congr fun z hz => ?_
  obtain ⟨p,hp,hx,rfl⟩ := region_point hz
  let L : E ≃L[ℝ] E := Atlas.differential hχ hx
  have he (v : E) : L ((covE D p X).comp (.inr ℝ ℝ E) v) =
      ((ContinuousLinearMap.snd ℝ ℝ E).comp ((D.covIn χ (rep χ fun q => ((0:ℝ),X q))
        (coords χ p)).comp (.inr ℝ ℝ E))) (L v) := by
    have h₁ := congrArg Prod.snd (D.cov_chart hX hχ hp hx ((0:ℝ),v))
    rw [frame_apply hχ hx,frame_apply hχ hx] at h₁
    exact h₁
  have h₂ := traceL_eq_of_intertwines (L := (L : E →L[ℝ] E)) ⟨L,rfl⟩ he
  rw [traceL_apply,traceL_eq_sum _ b] at h₂
  rw [coord_apply hx,sliceDiv_trace hp hX]
  exact h₂

/-- The restriction of a smooth spatial field to a slice is a smooth vector field. -/
theorem slice_section {t : ℝ} (ht : t ∈ J.carrier) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (T% (onSlice X t)) := fun x => by
  let p : ℝ × M := (t,x)
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Z : ℝ × M → ℝ × E := fun q => ((0:ℝ),X q)
  have hr : ContDiffWithinAt ℝ ∞ (rep χ Z) (side J.carrier E) (coords χ p) :=
    ((hX χ hχ) _ (mem_region.mpr ⟨ht,χ.map_source hx⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_univ.prod χ.open_target).mem_nhds
        ⟨mem_univ _,χ.map_source hx⟩))
  have hc : ContDiffAt ℝ ∞ (fun y : E => (rep χ Z (t,y)).2) (χ x) := by
    have h := hr.comp (f := fun y : E => (t,y)) (s := univ) (χ x)
      (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun y _ => ⟨ht,mem_univ _⟩
    exact contDiffAt_snd.comp _ (contDiffWithinAt_univ.mp h)
  have he : vectorCoords χ (onSlice X t) =ᶠ[𝓝 (χ x)] fun y : E => (rep χ Z (t,y)).2 := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hx)] with y hy
    have h := vectorCoords_apply hχ (χ.map_target hy) (onSlice X t)
    rw [χ.right_inv hy] at h
    exact h
  exact (Atlas.vectorCoords_regularAt_iff hχ hx (k := ∞) (by simp)).mp
    (hc.congr_of_eventuallyEq he)

theorem slice_diff {p : ℝ × M} (hp : p.1 ∈ J.carrier) : SliceDiff X p :=
  (slice_section hX hp p.2).mdifferentiableAt (by simp)

omit hX in
/-- `Div₄X = div_ΣX+X(log n)` on the slab. -/
theorem div4_log {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
    div4 D X p = sliceDiv D X p + diff J (fun q => Real.log (D.n q)) p ((0:ℝ),X p) := by
  rw [div4,logGrad_pair hp]

theorem smooth_div4 : SmoothFunction J E (div4 D X) := fun χ hχ => by
  have hl : SmoothFunction J E fun q : ℝ × M => Real.log (D.n q) := fun χ hχ =>
    (D.smooth_lapse χ hχ).log fun _ hz => (D.lapseIn_pos ⟨hz.1.1,hz.2.2⟩).ne'
  refine ((smooth_sliceDiv (D := D) hX χ hχ).add (smooth_diff D hl hX χ hχ)).congr fun z hz => ?_
  exact div4_log (p := (z.1,χ.symm z.2)) hz.1.1

end Curvature.Optical.Canonical
