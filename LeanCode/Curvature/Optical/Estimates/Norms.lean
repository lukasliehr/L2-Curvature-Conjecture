import Curvature.Measure.LengthTriangle
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Norm inequalities for incoming faces

Remark 75.57 (`st:fd109-3:norm-inequalities`). Apply the scalar
inequalities to the fibre lengths on the base of a smooth metric
bundle. The extended inequalities do not require integrability.
-/

open MeasureTheory Bundle Manifold
open scoped ENNReal Bundle ContDiff Manifold

namespace Curvature.Optical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}

theorem scalar_triangle (hp : 1 ≤ p) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ :=
  eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp

theorem scalar_mono {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_real (fun x => (Real.norm_eq_abs _).trans_le (h x))

theorem contraction_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y

section Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [MeasurableSpace M] [OpensMeasurableSpace M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [IsContMDiffRiemannianBundle I ∞ A V]
    {s t : ∀ x, V x} {ν : Measure M}

local notation "B" => I.prod 𝓘(ℝ,A)

theorem measurable_length (hs : ContMDiff I B ∞ (T% s)) :
    Measurable (fun x => ‖s x‖) := by
  have hc := (ContMDiff.inner_bundle (b := id) (v := s) (w := s) hs hs).continuous
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using! hc.sqrt.measurable

theorem section_triangle (hp : 1 ≤ p) (hs : ContMDiff I B ∞ (T% s))
    (ht : ContMDiff I B ∞ (T% t)) :
    eLpNorm (fun x => ‖s x + t x‖) p ν ≤
      eLpNorm (fun x => ‖s x‖) p ν + eLpNorm (fun x => ‖t x‖) p ν := by
  refine le_trans (scalar_mono ?_) (scalar_triangle hp (measurable_length hs) (measurable_length ht))
  exact fun x => (abs_of_nonneg (norm_nonneg _)).trans_le (norm_add_le _ _)

theorem finite_section_triangle (hp : 1 ≤ p) (hs : ContMDiff I B ∞ (T% s))
    (ht : ContMDiff I B ∞ (T% t)) (hsp : MemLp (fun x => ‖s x‖) p ν)
    (htp : MemLp (fun x => ‖t x‖) p ν) :
    MemLp (fun x => ‖s x + t x‖) p ν ∧
    lpNorm (fun x => ‖s x + t x‖) p ν ≤
      lpNorm (fun x => ‖s x‖) p ν + lpNorm (fun x => ‖t x‖) p ν := by
  obtain ⟨hm, _, hb⟩ := length_triangle hp (measurable_length (hs.add_section ht))
    (fun x => norm_nonneg _) hsp htp (.of_forall fun x => norm_add_le _ _)
  rw [toReal_eLpNorm hm.1, toReal_eLpNorm hsp.1, toReal_eLpNorm htp.1] at hb
  exact ⟨hm, hb⟩

end Sections
end Curvature.Optical
