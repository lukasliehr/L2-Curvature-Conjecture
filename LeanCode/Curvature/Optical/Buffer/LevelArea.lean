import Curvature.Measure.Coarea.Regular
import Curvature.Measure.ChartDensity.Slice
import Curvature.Optical.Buffer.Density

/-!
# The area of a level in a global chart

Let `e` be a diffeomorphism from `ℝ × ℝ²` to `ℝ³` with `u(e(s,y)) = s`. Then the induced area of
the level `{u = s}` is the push-forward by `e(s,·)` of `√det((de_s)* g de_s) dy`. This is the
area density used for the sections and faces of `st:fm093-2:buffer-input` in optical charts.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space)
open Coarea (RegularLevel)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "V₂" => RegularLevel.Free Space
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The free coordinates of the level library are those of ℝ². -/
def free : R₂ ≃ₗᵢ[ℝ] V₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by simp))

/-- The Gram matrix of the first derivatives of a map into ℝ³. -/
theorem areaMatrix_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : BilinearField 𝓘(ℝ,Space) Space) (Y : F → Space) (b : OrthonormalBasis (Fin 2) ℝ F) (y : F)
    (i k : Fin 2) : areaMatrix g Y univ b y i k =
      g (Y y) (fderiv ℝ Y y (b i) : Space) (fderiv ℝ Y y (b k) : Space) := by
  rw [areaMatrix,Matrix.of_apply,mfderivWithin_univ,mfderiv_eq_fderiv]
  rfl

/-- A linear isometry of the parameters does not change the Gram matrix. -/
theorem areaMatrix_isometry {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] (g : BilinearField 𝓘(ℝ,Space) Space)
    {Y : F → Space} (hY : Differentiable ℝ Y) (L : F ≃ₗᵢ[ℝ] F') (b : OrthonormalBasis (Fin 2) ℝ F)
    (y : F) : areaMatrix g (fun w => Y (L.symm w)) univ (b.map L) (L y) =
      areaMatrix g Y univ b y := by
  have hd (v : F) : fderiv ℝ (fun w => Y (L.symm w)) (L y) (L v) = fderiv ℝ Y y v := by
    have h : HasFDerivAt (fun w => Y (L.symm w))
        ((fderiv ℝ Y y).comp (L.symm.toContinuousLinearEquiv : F' →L[ℝ] F)) (L y) :=
      HasFDerivAt.comp (g := Y) (L y) (by
        change HasFDerivAt Y (fderiv ℝ Y y) (L.symm (L y))
        rw [L.symm_apply_apply]
        exact (hY y).hasFDerivAt) L.symm.toContinuousLinearEquiv.hasFDerivAt
    rw [h.fderiv]
    exact congrArg (fderiv ℝ Y y) (L.symm_apply_apply v)
  ext i k
  rw [areaMatrix_apply,areaMatrix_apply,OrthonormalBasis.map_apply,OrthonormalBasis.map_apply,
    hd,hd,L.symm_apply_apply]

variable {g : BilinearField 𝓘(ℝ,Space) Space} {u : Space → ℝ} (h : RegularLevel g univ u)
    (e : (ℝ × R₂) ≃ₘ[ℝ] Space) (he : ∀ z, u (e z) = z.1) (s : ℝ)

/-- The linear change from the labels to the coordinates of the level library. -/
def labelChange : (ℝ × R₂) ≃L[ℝ] Space :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr free.toContinuousLinearEquiv).trans h.split.symm

theorem split_change (z : ℝ × R₂) : h.split (labelChange h z) = (z.1,free z.2) :=
  h.split.apply_symm_apply _

/-- The foliated chart of the level library given by `e`. -/
def folio : h.Folio where
  chart := (e.symm.toHomeomorph.trans (labelChange h).toHomeomorph).toOpenPartialHomeomorph
  smooth := (mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨((labelChange h).contDiff.contMDiff.comp e.symm.contMDiff).contMDiffOn,
      (e.contMDiff.comp (labelChange h).symm.contDiff.contMDiff).contMDiffOn⟩
  subset := Subset.rfl
  coordinates := by
    intro x _
    change (h.split (labelChange h (e.symm x))).1 = _
    rw [split_change,← he,e.apply_symm_apply]

/-- The chart of a level. -/
def levelChart : OpenPartialHomeomorph (RegularLevel.level univ u s) V₂ :=
  ((folio h e he).slice s).coordinates ⟨e (s,0),mem_univ _,he _⟩

theorem levelChart_symm (y : R₂) : ((levelChart h e he s).symm (free y)).val = e (s,y) := by
  let B := (folio h e he).slice s
  let p : RegularLevel.level univ u s := ⟨e (s,0),mem_univ _,he _⟩
  change (B.inverseParam p (free y)).val = _
  rw [B.inverseParam_apply p (show free y ∈ B.target from trivial)]
  change e ((labelChange h).symm (h.split.symm (s,free y))) = _
  exact congrArg e ((labelChange h).symm_apply_eq.mpr (by
    rw [← split_change h (s,y),h.split.symm_apply_apply]))

theorem levelChart_atlas : letI := (h.embedded s).charted
    levelChart h e he s ∈ maximalAtlas 𝓘(ℝ,V₂) ∞ (RegularLevel.level univ u s) :=
  (folio h e he).slice_atlas (h.embedded s) _

include he in
/-- The induced area of a level is the push-forward of its area density. -/
theorem level_area [MeasurableSpace Space] [BorelSpace Space] :
    (h.area s).map Subtype.val = (volume.withDensity fun y : R₂ =>
      ENNReal.ofReal √(areaMatrix g (fun y => e (s,y)) univ std y).det).map fun y => e (s,y) := by
  letI := (h.embedded s).charted
  letI := (h.embedded s).manifold
  let χ := MetricCoordinates.fromAtlas (levelChart_atlas h e he s)
  let Y : R₂ → Space := fun y => e (s,y)
  have hY : Differentiable ℝ Y :=
    (e.contMDiff.contDiff.differentiable (by simp)).comp (differentiable_const s |>.prodMk
      differentiable_id)
  have hm : Measurable Y := hY.continuous.measurable
  have hj : ContMDiff 𝓘(ℝ,V₂) 𝓘(ℝ,Space) 1 (Subtype.val : RegularLevel.level univ u s → Space) :=
    (h.embedded s).inclusion_smooth.of_le (by simp)
  have ha : h.area s = (h.induced s).toSmoothMetric.volumeMeasure ((std).map free) :=
    (h.induced s).toSmoothMetric.volumeMeasure_basis _ _
  have hn (x : Space) (v : TangentSpace 𝓘(ℝ,Space) x) : 0 ≤ g x v v := by
    by_cases hv : v = 0
    · rw [hv,map_zero]
    · exact (h.metric.positive x v hv).le
  have hf : Subtype.val ∘ χ.toFun = fun w => Y (free.symm w) := funext fun w => by
    obtain ⟨y,rfl⟩ := free.surjective w
    rw [free.symm_apply_apply]
    exact levelChart_symm h e he s y
  ext T hT
  have hi : χ.invFun '' (Subtype.val ⁻¹' T) = free '' (Y ⁻¹' T) := by
    ext w
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨y,hy⟩ := free.surjective (χ.invFun q)
      refine ⟨y,?_,hy⟩
      have hr : χ.toFun (free y) = q := by
        rw [hy]
        exact (levelChart h e he s).left_inv (mem_univ q)
      change e (s,y) ∈ T
      rw [← levelChart_symm h e he s y]
      exact (congrArg Subtype.val hr).symm ▸ hq
    · rintro ⟨y,hy,rfl⟩
      refine ⟨χ.toFun (free y),?_,(levelChart h e he s).right_inv (mem_univ _)⟩
      change ((levelChart h e he s).symm (free y)).val ∈ T
      rwa [levelChart_symm]
  rw [Measure.map_apply measurable_subtype_coe hT,Measure.map_apply hm hT,
    withDensity_apply _ (hm hT),ha,chart_area h.metric.symm hn ((std).map free) hj (h.induced s) χ
      (measurable_subtype_coe hT) (subset_univ _),hi,hf,
    ← free.measurePreserving.setLIntegral_comp_emb free.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun y => ?_
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det)
    (areaMatrix_isometry g hY free std y)

end Curvature.Optical.Buffer
