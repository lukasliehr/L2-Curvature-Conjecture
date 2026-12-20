import Curvature.Geometry.Clock
import Curvature.Geometry.RicciFrames
import Curvature.Geometry.MetricDefinitions.Pairing

/-!
# Gradient coordinates and the first-linear Hermitian convention

Part 6, Definition 30.6 (`st:coarea:conventions`), item C1.
The component formulas are identities on the actual tangent spaces.
Real and imaginary parts of a complex tensor are real tensors on the
same underlying vector space, so real contractions also give the answer
on complex tensors.
-/

open Filter Set Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Curvature

open Chart

section Gradient

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} {p a : M} {G : E → Form E} {U : Set E}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SmoothMetric.gradient_unique (hg : SmoothMetric I g) (f : M → ℝ)
    (v : TangentSpace I p) (h : ∀ w, g p v w = mvfderiv I f p w) :
    v = gradient I g f p := by
  apply hg.nondegenerate p
  ext w
  exact (h w).trans (hg.gradient_pairing f p w).symm

/-- Coordinate formula for raising a differential, valid at a boundary. -/
theorem SmoothMetric.gradient_components (hg : SmoothMetric I g)
    (A : MetricRepresentative I g a p G U) (b : Basis ι ℝ E) (f : M → ℝ) (i : ι) :
    b.repr (chartD I a p (gradient I g f p)) i =
      ∑ j, (gram (G (extChartAt I a p)) b)⁻¹ i j * mvfderiv I f p ((chartD I a p).inverse (b j)) := by
  rw [A.metric.coord_inverse_gram A.mem b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := A.eval A.source A.mem (gradient I g f p) ((chartD I a p).inverse (b j))
  rw [(chartD_invertible I A.source).self_apply_inverse, hg.gradient_pairing] at h
  rw [h]

/-- Equation `st:coarea:gradient-pairing` with both sums explicit. -/
theorem SmoothMetric.gradient_pairing_components (hg : SmoothMetric I g)
    (A : MetricRepresentative I g a p G U) (b : Basis ι ℝ E) (f h : M → ℝ) :
    g p (gradient I g f p) (gradient I g h p) =
      ∑ i, ∑ j, (gram (G (extChartAt I a p)) b)⁻¹ i j *
        mvfderiv I f p ((chartD I a p).inverse (b i)) *
        mvfderiv I h p ((chartD I a p).inverse (b j)) := by
  rw [hg.gradient_pairing f]
  let v := gradient I g h p
  have he : v = (chartD I a p).inverse (∑ i, b.repr (chartD I a p v) i • b i) := by
    rw [b.sum_repr, (chartD_invertible I A.source).inverse_apply_self]
  change mvfderiv I f p v = _
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold v
  rw [map_smul, map_smul, smul_eq_mul, hg.gradient_components A b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Gradient

namespace Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}

/-- A complex tensor is specified by its real and imaginary parts. -/
abbrev ComplexTensor (V : Type*) [AddCommGroup V] [Module ℝ V] (r s : ℕ) :=
  Tensor V r s × Tensor V r s

def complexMetricPair (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : ComplexTensor V r s) : ℂ :=
  ⟨metricPair L r s F.1 G.1 + metricPair L r s F.2 G.2,
    metricPair L r s F.2 G.1 - metricPair L r s F.1 G.2⟩

def complexMetricNorm (L : V ≃ₗ[ℝ] Dual ℝ V) (F : ComplexTensor V r s) : ℝ :=
  Real.sqrt (complexMetricPair L F F).re

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V}
    {L : V ≃ₗ[ℝ] Dual ℝ V}

def complexComponents (b : Basis ι ℝ V) (F : ComplexTensor V r s) (i : Index ι r s) : ℂ :=
  ⟨components b r s F.1 i, components b r s F.2 i⟩

theorem complexMetricPair_components (b : Basis ι ℝ V) (hs : ∀ u v, L u v = L v u)
    (F G : ComplexTensor V r s) :
    let M := Matrix.of fun i j ↦ L (b i) (b j)
    complexMetricPair L F G = ∑ I : Index ι r s, ∑ J : Index ι r s,
      complexComponents b F I * conj (complexComponents b G J) *
        (((∏ i, M (I.1 i) (J.1 i)) * ∏ j, M⁻¹ (I.2 j) (J.2 j) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [complexMetricPair, metricPair_components b L hs, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [complexComponents, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [complexMetricPair, metricPair_components b L hs, Complex.im_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [complexComponents, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

theorem complexMetricPair_ortho (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F G : ComplexTensor V r s) :
    complexMetricPair L F G = ∑ i, complexComponents b F i * conj (complexComponents b G i) := by
  apply Complex.ext
  · simp [complexMetricPair, metricPair_ortho hb, complexComponents, Finset.sum_add_distrib]
  · simp [complexMetricPair, metricPair_ortho hb, complexComponents, Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm]

theorem complexMetricNorm_ortho (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F : ComplexTensor V r s) :
    complexMetricNorm L F = Real.sqrt (∑ i, ‖complexComponents b F i‖ ^ 2) := by
  rw [complexMetricNorm, complexMetricPair_ortho hb]
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Tensor

end Curvature
