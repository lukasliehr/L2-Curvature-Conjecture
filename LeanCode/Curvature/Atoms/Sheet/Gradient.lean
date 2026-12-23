import Curvature.Atoms.Setting.Screen
import Curvature.Atoms.Sheet.Measure
import Curvature.Measure.Coarea.Signed

/-!
# The section gradient on an optical level

For `st:strategyoftheproof:bootstrap` and `st:fd156-1:faces`. On the null face given by a level
of an optical phase the gradient of a scalar along the sections is its spatial gradient without
the component on `N`. This is the gradient used in the norms on fixed phase faces.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace
open Bel.Boundary

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] {f : N → ℝ}

include h

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] in
theorem Nfield_eq {p : M} {n : TangentSpace J (j p)} (hn : h.L p = normal J g t (j p) + n) :
    h.Nfield p = n := by
  rw [Nfield,hn,add_sub_cancel_left]

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] in
theorem screenGradient_eq {p : M} {n : TangentSpace J (j p)}
    (hn : h.L p = normal J g t (j p) + n) : h.screenGradient f p =
      Coarea.sliceGradient J g t f (j p) - g (j p) (Coarea.sliceGradient J g t f (j p)) n • n := by
  rw [screenGradient,h.Nfield_eq hn]
  rfl

/-- The section gradient has the length of the ambient screen gradient. -/
theorem sectionGradient_eq (hf : SmoothScalar J f) (p : M) :
    h.sectionGradient (f ∘ j) p = √(g (j p) (h.screenGradient f p) (h.screenGradient f p)) := by
  let q : Section (t ∘ j) (t (j p)) := ⟨p,rfl⟩
  letI := (h.charts (t (j p))).charted
  letI := (h.charts (t (j p))).manifold
  have hG := h.section_metric (t (j p))
  letI := tangent_finite 𝓘(ℝ,Plane) q
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (inducedField 𝓘(ℝ,Plane) J
    (j ∘ (Subtype.val : Section (t ∘ j) (t (j p)) → M)) g q).toBilinForm)
    (hG.symm q) (hG.positive q) ((tangent_finrank q).trans finrank_euclideanSpace_fin)
  have hs := h.sectionGradient_sq (t (j p))
    ((Coarea.scalar_contMDiff hf).comp h.smooth) q b hb
  have hz := h.screen_gradient (t (j p)) hf q
  refine (Real.sqrt_sq (Real.sqrt_nonneg _ : 0 ≤ h.sectionGradient (f ∘ j) p)).symm.trans ?_
  refine congrArg Real.sqrt (hs.trans ?_)
  rw [← hz]
  let v := Curvature.gradient 𝓘(ℝ,Plane) (inducedField 𝓘(ℝ,Plane) J
    (j ∘ (Subtype.val : Section (t ∘ j) (t (j p)) → M)) g)
    (f ∘ (j ∘ (Subtype.val : Section (t ∘ j) (t (j p)) → M))) q
  refine Eq.trans ?_ (hb.squared v).symm
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  exact (hG.toSmoothMetric.gradient_pairing _ _ _).symm.trans (hb.coord v i)

end Curvature.Atoms.NullFace

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : Time.Domain} {t u f : M → ℝ} {g : BilinearField I M} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M] {a b : ℝ}

theorem nullFace_screen (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (s : ℝ) (p : Sheet u s) :
    letI := (h.faceAtlas s).charted
    (h.nullFace ho hI hab hJ s).screenGradient f p = h.angular f p.val := by
  letI := (h.faceAtlas s).charted
  have hN : (h.nullFace ho hI hab hJ s).Nfield p = h.N p.val := by
    refine (congrArg (· - normal I g t p.val) (h.nullFace_L ho hI hab hJ s p)).trans ?_
    exact add_sub_cancel_left _ _
  change sliceGradient I g t f p.val - _ • _ = _
  rw [hN]
  rfl

/-- The norm of the section gradient on a level of an optical phase. -/
theorem nullFace_gradient (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (hf : SmoothScalar I f) (s : ℝ) (p : Sheet u s) :
    letI := (h.faceAtlas s).charted
    letI := (h.faceAtlas s).manifold
    (h.nullFace ho hI hab hJ s).sectionGradient (f ∘ Subtype.val) p = h.angularLength f p.val := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  rw [(h.nullFace ho hI hab hJ s).sectionGradient_eq hf,h.nullFace_screen ho hI hab hJ]
  rfl

end Curvature.Coarea.NullSetting
