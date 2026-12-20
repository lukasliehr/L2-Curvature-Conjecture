import Curvature.Geometry.Intrinsic
import Mathlib.Tactic.Linarith

/-!
# Algebraic Bianchi and pair symmetry

Part 2, Proposition 10.26, `sc:geometry:algebraic-bianchi`. Differentiate
torsion-freeness and metric compatibility on an open representative. Their
consequences hold at every point of the original side, including its boundary.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {x : E}

/-- The four-slot curvature value in the manuscript's order. -/
def curvatureValue (g : E → Form E) (x u v z w : E) : ℝ :=
  g x (curvatureOp (christoffel g) x u v w) z

theorem curvatureValue_swap_first (g : E → Form E) (x u v z w : E) :
    curvatureValue g x u v z w = -curvatureValue g x v u z w := by
  simp only [curvatureValue, curvatureOp_apply, map_sub, sub_apply, neg_sub]

namespace IsMetricOn

variable [CompleteSpace E]

theorem fderiv_christoffel_symm (hg : IsMetricOn g U) (hx : x ∈ U) (u v w : E) :
    fderiv ℝ (christoffel g) x u v w = fderiv ℝ (christoffel g) x u w v := by
  have hd := ((hg.smooth_christoffel.contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he := hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn x hx) hx
    (hasFDerivAt_eval (hasFDerivAt_eval hd v) w)
    (hasFDerivAt_eval (hasFDerivAt_eval hd w) v)
    (fun _ hy => hg.christoffel_symm hy v w)
  exact DFunLike.congr_fun he u

/-- Vector form of the first Bianchi identity. -/
theorem first_bianchi (hg : IsMetricOn g U) (hx : x ∈ U) (u v w : E) :
    curvatureOp (christoffel g) x u v w + curvatureOp (christoffel g) x v w u +
      curvatureOp (christoffel g) x w u v = 0 := by
  simp only [curvatureOp_apply]
  rw [hg.fderiv_christoffel_symm hx u v w, hg.fderiv_christoffel_symm hx v w u,
    hg.fderiv_christoffel_symm hx w u v, hg.christoffel_symm hx v w,
    hg.christoffel_symm hx w u, hg.christoffel_symm hx u v]
  abel

/-- Differentiate compatibility with the three slots held constant. -/
theorem compatible_deriv (hg : IsMetricOn g U) (hx : x ∈ U) (u v z w : E) :
    fderiv ℝ (fderiv ℝ g) x u v z w =
      (g x (fderiv ℝ (christoffel g) x u v z) w +
        fderiv ℝ g x u (christoffel g x v z) w) +
      (g x z (fderiv ℝ (christoffel g) x u v w) +
        fderiv ℝ g x u z (christoffel g x v w)) := by
  have h := hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have hdd := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hΓ := ((hg.smooth_christoffel.contDiffAt
    (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hl := hasFDerivAt_eval (hasFDerivAt_eval (hasFDerivAt_eval hdd v) z) w
  have hΓv := hasFDerivAt_eval hΓ v
  have hr := (hasFDerivAt_eval (hd.clm_apply (hasFDerivAt_eval hΓv z)) w).add
    ((hasFDerivAt_eval hd z).clm_apply (hasFDerivAt_eval hΓv w))
  have he := hasFDerivAt_unique_on (hg.isOpen.uniqueDiffOn x hx) hx hl hr
    (fun _ hy => hg.compatible hy v z w)
  exact DFunLike.congr_fun he u

/-- The curvature operator is skew with respect to the metric. -/
theorem curvatureValue_swap_last (hg : IsMetricOn g U) (hx : x ∈ U) (u v z w : E) :
    curvatureValue g x u v z w = -curvatureValue g x u v w z := by
  have hd := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v
  have he := DFunLike.congr_fun (DFunLike.congr_fun hd w) z
  rw [hg.compatible_deriv hx, hg.compatible_deriv hx] at he
  simp only [hg.compatible hx] at he
  unfold curvatureValue
  rw [hg.symm x hx (curvatureOp (christoffel g) x u v z)]
  simp only [curvatureOp_apply, map_add, map_sub, sub_apply, add_apply]
  linarith only [he]

theorem cyclic (hg : IsMetricOn g U) (hx : x ∈ U) (u v z w : E) :
    curvatureValue g x u v z w + curvatureValue g x v z u w + curvatureValue g x z u v w = 0 := by
  rw [hg.curvatureValue_swap_last hx u v, hg.curvatureValue_swap_last hx v z,
    hg.curvatureValue_swap_last hx z u]
  have H := congrArg (fun a => g x a w) (hg.first_bianchi hx u v z)
  simp only [map_add, add_apply, map_zero, zero_apply] at H
  unfold curvatureValue
  linarith only [H]

private theorem pair_step (hg : IsMetricOn g U) (hx : x ∈ U) (u v z w : E) :
    curvatureValue g x u v z w = curvatureValue g x u z v w - curvatureValue g x v z u w := by
  have h := hg.cyclic hx u v z w
  rw [curvatureValue_swap_first g x z u] at h
  linarith only [h]

theorem pair_symmetry (hg : IsMetricOn g U) (hx : x ∈ U) (u v z w : E) :
    curvatureValue g x u v z w = curvatureValue g x z w u v := by
  have h₁ := hg.pair_step hx u v z w
  have h₂ := hg.pair_step hx u v w z
  have h₃ := hg.pair_step hx z w u v
  have h₄ := hg.pair_step hx z w v u
  rw [hg.curvatureValue_swap_last hx u v w z] at h₂
  rw [curvatureValue_swap_first g x z u, curvatureValue_swap_first g x w u,
    hg.curvatureValue_swap_last hx u z w v, hg.curvatureValue_swap_last hx u w z v] at h₃
  rw [hg.curvatureValue_swap_last hx z w v u, curvatureValue_swap_first g x z v,
    curvatureValue_swap_first g x w v, hg.curvatureValue_swap_last hx v z w u,
    hg.curvatureValue_swap_last hx v w z u] at h₄
  linarith only [h₁, h₂, h₃, h₄]

end IsMetricOn

end Curvature.Chart

namespace Curvature.SmoothMetric

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}

/-- The vector-valued curvature on the tangent space, obtained by returning the
curvature operator in the centered chart to the ambient tangent space. -/
def mixed (p : M) (u v w : TangentSpace I p) : TangentSpace I p :=
  (chartD I p p).inverse
    (curvatureOp (christoffel (hg.representative p)) (extChartAt I p p)
      (chartD I p p u) (chartD I p p v) (chartD I p p w))

/-- The order-zero curvature jet evaluated on four vectors. -/
def four (p : M) (u v z w : TangentSpace I p) : ℝ :=
  hg.jet 0 p ![u, v, z, w]

theorem four_eq (u v z w : TangentSpace I p) :
    hg.four p u v z w = curvatureValue (hg.representative p) (extChartAt I p p)
      (chartD I p p u) (chartD I p p v) (chartD I p p z) (chartD I p p w) := rfl

theorem lower_mixed (u v z w : TangentSpace I p) :
    hg.four p u v z w = g p (hg.mixed p u v w) z := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  rw [← hP.eval hP.source hP.mem, mixed, (chartD_invertible I hP.source).self_apply_inverse]
  rfl

theorem mixed_eq (hatlas : HasChartExtensions I I (id : M → M)) {a : M}
    {G : E → Form E} {U : Set E} (hG : MetricRepresentative I g a p G U)
    (u v w : TangentSpace I p) :
    chartD I a p (hg.mixed p u v w) =
      curvatureOp (christoffel G) (extChartAt I a p)
        (chartD I a p u) (chartD I a p v) (chartD I a p w) := by
  apply (hG.metric.invertible _ hG.mem).injective
  ext z
  obtain ⟨z, rfl⟩ := (chartD_invertible I hG.source).surjective z
  rw [hG.eval hG.source hG.mem, ← hg.lower_mixed, four, hg.jet_eq hatlas hG]
  rfl

/-- Antisymmetry in the curvature directions. -/
theorem four_swap_first (u v z w : TangentSpace I p) :
    hg.four p u v z w = -hg.four p v u z w := by
  rw [four_eq, four_eq, curvatureValue_swap_first]

/-- Metric skewness in the last pair. -/
theorem four_swap_last (u v z w : TangentSpace I p) :
    hg.four p u v z w = -hg.four p u v w z := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_, hP⟩ := hg.representative_spec p
  rw [four_eq, four_eq, hP.metric.curvatureValue_swap_last hP.mem]

/-- `sc:geometry:pair-symmetry`. -/
theorem pair_symmetry (u v z w : TangentSpace I p) :
    hg.four p u v z w = hg.four p z w u v := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_, hP⟩ := hg.representative_spec p
  rw [four_eq, four_eq, hP.metric.pair_symmetry hP.mem]

/-- `sc:geometry:first-bianchi`. -/
theorem first_bianchi (u v w : TangentSpace I p) :
    hg.mixed p u v w + hg.mixed p v w u + hg.mixed p w u v = 0 := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨_, hP⟩ := hg.representative_spec p
  unfold mixed
  rw [← map_add, ← map_add, hP.metric.first_bianchi hP.mem, map_zero]

end Curvature.SmoothMetric
