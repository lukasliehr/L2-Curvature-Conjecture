import Curvature.Optical.AngularGeometry.Cuts
import Curvature.Optical.PhaseSlab.Faces

/-!
# Sections of a regular function on a slab

The sections of Definition `st:fm139-1:cap-data`, where the function `u_ω` need not solve an
equation. On every slice it is a regular function, so that its sections carry the induced area,
which is zero for an empty section. The factor `|∇u|⁻¹` is continuous up to the included times. For
an optical phase the areas are those of `Optical.PhaseSlab`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.Slab (side coord)
open Optical.ClosedData (coords)
open Atlas (differential)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A smooth function on the slab whose slice gradient does not vanish. -/
structure Regular (D : NormalSlab J E M) (v : ℝ × M → ℝ) : Prop where
  smooth : SmoothFunction J E v
  gradient : ∀ p : ℝ × M, p.1 ∈ J.carrier → D.grad p v ≠ 0

/-- The inverse length `b = |∇v|⁻¹` of the slice gradient. -/
def lapse (D : NormalSlab J E M) (v : ℝ × M → ℝ) (p : ℝ × M) : ℝ := (D.length p (D.grad p v))⁻¹

variable {D : NormalSlab J E M} {v : ℝ × M → ℝ} {t s : ℝ}

namespace Regular

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem square_pos (h : Regular D v) {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
    0 < D.h p.1 p.2 (D.grad p v) (D.grad p v) :=
  (D.riemannian p.1 hp).positive p.2 _ (h.gradient p hp)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lapse_pos (h : Regular D v) {p : ℝ × M} (hp : p.1 ∈ J.carrier) : 0 < lapse D v p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (h.square_pos hp))

/-- On every slice the function is regular. -/
theorem level (h : Regular D v) (ht : t ∈ J.carrier) :
    Coarea.RegularLevel (D.h t) univ (fun x => v (t,x)) where
  dimension := by rw [D.dimension]; norm_num
  metric := D.riemannian t ht
  open_set := isOpen_univ
  smooth := (PositivePhase.slice_smooth h.smooth ht).contMDiffOn
  regular x _ hx := by
    have h₁ := D.grad_pair (p := (t,x)) ht v (D.grad (t,x) v)
    rw [hx] at h₁
    exact (h.square_pos (p := (t,x)) ht).ne' h₁

theorem level_lapse (h : Regular D v) (ht : t ∈ J.carrier) (x : M) :
    (h.level ht).lapse x = lapse D v (t,x) := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The slice differential within the slab is continuous up to the included endpoints. -/
theorem differential_continuous (h : Regular D v) {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContinuousOn (fderivWithin ℝ (coord χ v) (side J.carrier E)) (region J χ) := by
  intro z hz
  have hn : (univ : Set ℝ) ×ˢ χ.target ∈ 𝓝 z :=
    (isOpen_univ.prod χ.open_target).mem_nhds hz.2
  have h₁ : ContDiffWithinAt ℝ ∞ (coord χ v) (side J.carrier E) z :=
    (h.smooth χ hχ z hz).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)
  exact ((h₁.fderivWithin_right (m := 0) (side_unique J E) (by simp) hz.1).continuousWithinAt).mono
    inter_subset_left

/-- The inverse length of the gradient is continuous on the slab, up to the included endpoints. -/
theorem lapse_continuous (h : Regular D v) : ContinuousOn (lapse D v) (space J M) := by
  rintro p ⟨hp,-⟩
  let χ := chartAt E p.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
  have hx : p.2 ∈ χ.source := mem_chart_source E p.2
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let α (z : ℝ × E) : E →L[ℝ] ℝ :=
    (fderivWithin ℝ (coord χ v) (side J.carrier E) z).comp (.inr ℝ ℝ E)
  let q (z : ℝ × E) : ℝ := α z ((D.spatialIn χ z).inverse (α z))
  have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
  have hz' : (coords χ p).1 ∈ J.carrier ∧ (coords χ p).2 ∈ χ.target := ⟨hp,χ.map_source hx⟩
  have hα : ContinuousWithinAt α (region J χ) (coords χ p) :=
    ((h.differential_continuous hχ) _ hz).clm_comp continuousWithinAt_const
  have hs : ContinuousWithinAt (fun z => (D.spatialIn χ z).inverse) (region J χ) (coords χ p) :=
    ((D.spatialIn_invertible hz' hχ).contDiffAt_map_inverse (n := 0)).continuousAt
      |>.comp_continuousWithinAt
        ((D.smooth_spatialIn hz' hχ).continuousWithinAt.mono inter_subset_left)
  have hq : ContinuousWithinAt q (region J χ) (coords χ p) := hα.clm_apply (hs.clm_apply hα)
  have he {r : ℝ × M} (hr : r ∈ space J M ∩ univ ×ˢ χ.source) :
      D.h r.1 r.2 (D.grad r v) (D.grad r v) = q (coords χ r) := by
    have hr' : coords χ r ∈ region J χ := mem_region.mpr ⟨hr.1.1,χ.map_source hr.2.2⟩
    have hd : DifferentiableWithinAt ℝ (coord χ v) (side J.carrier E) (coords χ r) :=
      ((h.smooth χ hχ _ hr').mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((isOpen_univ.prod χ.open_target).mem_nhds hr'.2))).differentiableWithinAt (by simp)
    have hg := D.grad_chart hχ hr.1.1 hr.2.2 hd
    rw [← D.spatialIn_coords hχ hr.2.2,hg,(D.spatialIn_invertible
      ⟨hr.1.1,χ.map_source hr.2.2⟩ hχ).self_apply_inverse]
  have hc : ContinuousAt (coords χ) p := continuousAt_fst.prodMk
    ((χ.continuousAt hx).comp continuousAt_snd)
  have hm : MapsTo (coords χ) (space J M ∩ univ ×ˢ χ.source) (region J χ) :=
    fun r hr => mem_region.mpr ⟨hr.1.1,χ.map_source hr.2.2⟩
  have hn : (univ : Set ℝ) ×ˢ χ.source ∈ 𝓝 p :=
    (isOpen_univ.prod χ.open_source).mem_nhds ⟨mem_univ _,hx⟩
  have h₁ : ContinuousWithinAt (fun r => D.h r.1 r.2 (D.grad r v) (D.grad r v))
      (space J M ∩ univ ×ˢ χ.source) p :=
    (ContinuousWithinAt.comp hq hc.continuousWithinAt hm).congr (fun r hr => he hr)
      (he ⟨⟨hp,mem_univ _⟩,mem_univ _,hx⟩)
  have h₂ := (h₁.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hn)).sqrt
  exact h₂.inv₀ (Real.sqrt_pos.mpr (h.square_pos hp)).ne'

end Regular

section Area

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

open Classical in
/-- The induced area `dA_t` of the section `{v = s} ∩ Σ_t`, as a measure on the slice. -/
def area (D : NormalSlab J E M) (v : ℝ × M → ℝ) (t s : ℝ) : Measure M :=
  if h : t ∈ J.carrier ∧ Regular D v then ((h.2.level h.1).area s).map Subtype.val else 0

open Classical in
/-- The induced area with the coarea factor, `b dA_t`. -/
def weightedArea (D : NormalSlab J E M) (v : ℝ × M → ℝ) (t s : ℝ) : Measure M :=
  if h : t ∈ J.carrier ∧ Regular D v then (h.2.level h.1).slice s else 0

theorem area_outside (ht : t ∉ J.carrier) : area D v t s = 0 := dif_neg fun h => ht h.1

theorem lintegral_area (h : Regular D v) (ht : t ∈ J.carrier) {f : M → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂area D v t s =
      ∫⁻ x : Coarea.RegularLevel.level univ (fun x => v (t,x)) s, f x.val ∂(h.level ht).area s := by
  rw [area,dif_pos ⟨ht,h⟩,lintegral_map hf measurable_subtype_coe]

/-- The section area is carried by the section. -/
theorem area_compl (h : Regular D v) (t s : ℝ) : area D v t s {x | v (t,x) = s}ᶜ = 0 := by
  by_cases ht : t ∈ J.carrier
  · have hc : IsClosed {x | v (t,x) = s} :=
      isClosed_eq (PositivePhase.slice_smooth h.smooth ht).continuous continuous_const
    rw [area,dif_pos ⟨ht,h⟩,Measure.map_apply measurable_subtype_coe hc.measurableSet.compl]
    have he : (Subtype.val : Coarea.RegularLevel.level univ (fun x => v (t,x)) s → M) ⁻¹'
        {x | v (t,x) = s}ᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx x.property.2
    rw [he,measure_empty]
  · rw [area_outside ht]
    rfl

/-- An empty section has zero area. -/
theorem area_empty (h : Regular D v) (he : {x | v (t,x) = s} = ∅) : area D v t s = 0 := by
  have h0 := area_compl h t s
  rwa [he,compl_empty,Measure.measure_univ_eq_zero] at h0

variable [MeasurableSpace E] [BorelSpace E]

/-- The coarea formula `dμ_t = ds (b dA_t)` on a slice. -/
theorem coarea_area (h : Regular D v) (ht : t ∈ J.carrier) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sliceVolume D t =
      ∫⁻ s, ∫⁻ x, f x * ENNReal.ofReal (lapse D v (t,x)) ∂area D v t s := by
  have h₁ := ((h.level ht).coarea (stdOrthonormalBasis ℝ E) hf).2
  have hb : Measurable fun x : M => ENNReal.ofReal (lapse D v (t,x)) :=
    (continuousOn_univ.mp ((h.level ht).smooth_lapse).continuousOn).measurable.ennreal_ofReal
  rw [Measure.restrict_univ,← sliceVolume_eq D _ ht] at h₁
  rw [h₁]
  refine lintegral_congr fun s => ?_
  rw [lintegral_area h ht (f := fun x => f x * ENNReal.ofReal (lapse D v (t,x))) (hf.mul hb)]
  rfl

end Area

section Phase

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {O : Set A} (P : PositivePhase D G O) {θ : A}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- An optical phase is a regular function at every angle. -/
theorem of_phase (hθ : θ ∈ O) : Regular D (P.phase θ) where
  smooth := P.smooth_phase hθ
  gradient p hp h0 := by
    have h := P.rate_eq hp hθ
    have hz : D.h p.1 p.2 (P.gradU p θ) (P.gradU p θ) = 0 :=
      (congrArg (fun w : E => D.slice p w w) h0).trans (map_zero (D.slice p 0))
    have hl : D.length p (P.gradU p θ) = 0 := (congrArg Real.sqrt hz).trans Real.sqrt_zero
    exact (P.positive p hp θ hθ).ne' (h.trans hl)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- For an optical phase the inverse length of the gradient is the null lapse. -/
theorem lapse_phase {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    lapse D (P.phase θ) p = P.b p θ := congrArg (·⁻¹) (P.rate_eq hp hθ).symm

/-- For an optical phase the areas are those of the optical slab. -/
theorem area_phase (hθ : θ ∈ O) (t s : ℝ) :
    area D (P.phase θ) t s = sectionArea P t s θ := by
  by_cases ht : t ∈ J.carrier
  · rw [area,dif_pos ⟨ht,of_phase P hθ⟩,sectionArea_eq P ht hθ]
    rfl
  · rw [area_outside ht,sectionArea_outside P fun h => ht h.1]

end Phase

end Curvature.TransportCap
