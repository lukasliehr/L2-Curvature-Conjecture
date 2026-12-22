import Curvature.Connection.Connection.Regular
import Curvature.Geometry.DifferentialBianchi

/-!
# Product rule for the curvature on smooth fields

The first display in the proof of Lemma `st:connection:YM-lemma`. In a chart
the curvature applied to three smooth fields has an explicit smooth
representative. Its coordinate derivative and the Christoffel term of the
output combine to the covariant derivative of the curvature and one term for
each input. The formula holds in every direction, also at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {X Y Z : ∀ p : M, TangentSpace I p} {p a : M} {G : E → Form E}
    {X' Y' Z' : E → E} {U U₁ U₂ U₃ : Set E}

/-- The curvature of three smooth fields in one extended chart. -/
theorem mixed_representative (hg : SmoothMetric I g)
    (ha : HasChartExtensions I I (id : M → M)) (A : MetricRepresentative I g a p G U)
    (R₁ : VectorRepresentative I X a p X' U₁) (R₂ : VectorRepresentative I Y a p Y' U₂)
    (R₃ : VectorRepresentative I Z a p Z' U₃) :
    VectorRepresentative I (fun q => hg.mixed q (X q) (Y q) (Z q)) a p
      (fun y => curvatureOp (christoffel G) y (X' y) (Y' y) (Z' y)) (U ∩ (U₁ ∩ (U₂ ∩ U₃))) := by
  letI := FiniteDimensional.complete ℝ E
  have hr := contDiffOn_curvatureOp A.metric.isOpen A.metric.smooth_christoffel
  refine ⟨A.metric.isOpen.inter (R₁.isOpen.inter (R₂.isOpen.inter R₃.isOpen)),
    ⟨A.mem, R₁.mem, R₂.mem, R₃.mem⟩,
    (((hr.mono inter_subset_left).clm_apply (R₁.smooth.mono fun _ hy => hy.2.1)).clm_apply
      (R₂.smooth.mono fun _ hy => hy.2.2.1)).clm_apply (R₃.smooth.mono fun _ hy => hy.2.2.2), ?_⟩
  intro y hy
  obtain ⟨q, hq, rfl⟩ := (extChartAt I a).surjOn hy.1
  have P : MetricRepresentative I g a q G U := ⟨hq, hy.2.1, A.metric, A.agrees⟩
  dsimp only
  rw [vectorEntry_apply hq, hg.mixed_eq ha P, R₁.eval hq hy.2.2.1, R₂.eval hq hy.2.2.2.1,
    R₃.eval hq hy.2.2.2.2]

omit [FiniteDimensional ℝ E] in
/-- Coordinate product rule for a trilinear operator. -/
theorem fderiv_trilinear {R : E → Lin E (Lin E (Lin E E))} {x : E}
    (hR : DifferentiableAt ℝ R x) (hX : DifferentiableAt ℝ X' x) (hY : DifferentiableAt ℝ Y' x)
    (hZ : DifferentiableAt ℝ Z' x) (u : E) :
    fderiv ℝ (fun y => R y (X' y) (Y' y) (Z' y)) x u =
      fderiv ℝ R x u (X' x) (Y' x) (Z' x) + R x (fderiv ℝ X' x u) (Y' x) (Z' x) +
        R x (X' x) (fderiv ℝ Y' x u) (Z' x) + R x (X' x) (Y' x) (fderiv ℝ Z' x u) := by
  have h1 : DifferentiableAt ℝ (fun y => R y (X' y)) x := hR.clm_apply hX
  have h2 : DifferentiableAt ℝ (fun y => R y (X' y) (Y' y)) x := h1.clm_apply hY
  rw [fderiv_clm_apply h2 hZ, fderiv_clm_apply h1 hY, fderiv_clm_apply hR hX]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

/-- The covariant product rule for the curvature on three smooth fields. -/
theorem mixed_product (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hX : SmoothField I X) (hY : SmoothField I Y) (hZ : SmoothField I Z)
    (p : M) (u : TangentSpace I p) :
    hg.vectorDerivative (fun q => hg.mixed q (X q) (Y q) (Z q)) p u =
      hg.mixedDerivative p u (X p) (Y p) (Z p) +
        hg.mixed p (hg.vectorDerivative X p u) (Y p) (Z p) +
        hg.mixed p (X p) (hg.vectorDerivative Y p u) (Z p) +
        hg.mixed p (X p) (Y p) (hg.vectorDerivative Z p u) := by
  letI := FiniteDimensional.complete ℝ E
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨G, U, A⟩ := hg.local_extension p p hp
  obtain ⟨X', U₁, R₁⟩ := hX p p hp
  obtain ⟨Y', U₂, R₂⟩ := hY p p hp
  obtain ⟨Z', U₃, R₃⟩ := hZ p p hp
  have hd {f : E → E} {V : Set E} (hf : ContDiffOn ℝ ∞ f V) (hV : IsOpen V)
      (hx : extChartAt I p p ∈ V) : DifferentiableAt ℝ f (extChartAt I p p) :=
    (hf.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hr := contDiffOn_curvatureOp A.metric.isOpen A.metric.smooth_christoffel
  have hR := (hr.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).differentiableAt (by simp)
  have ht := fderiv_trilinear hR (hd R₁.smooth R₁.isOpen R₁.mem) (hd R₂.smooth R₂.isOpen R₂.mem)
    (hd R₃.smooth R₃.isOpen R₃.mem) (chartD I p p u)
  apply (chartD_invertible I hp).injective
  simp only [map_add]
  rw [hg.vectorDerivative_eval ha (mixed_smooth hg ha hX hY hZ) A
    (mixed_representative hg ha A R₁ R₂ R₃), hg.mixedDerivative_eq ha A, hg.mixed_eq ha A,
    hg.mixed_eq ha A, hg.mixed_eq ha A, hg.vectorDerivative_eval ha hX A R₁,
    hg.vectorDerivative_eval ha hY A R₂, hg.vectorDerivative_eval ha hZ A R₃, ht,
    ← R₁.eval hp R₁.mem, ← R₂.eval hp R₂.mem, ← R₃.eval hp R₃.mem]
  simp only [curvatureOpDerivative, map_add, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply]
  abel

end Curvature.Connection
