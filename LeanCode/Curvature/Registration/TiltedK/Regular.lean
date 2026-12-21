import Curvature.Registration.TiltedK.Regular.Field
import Curvature.Connection.Setting.External

/-!
# Smooth ambient extension by projection

For `st:fd034-2:tilted-k`, compute the metric, normal derivative and
both projections on one open set in each extended chart. The two
input vectors are full tangent vectors also at the two caps of the
reference slab. This construction needs no global frame or vacuum
equation.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {g : BilinearField I M}
    (h : IsLorentzian I g) (t : M → ℝ)

open Chart

theorem extendedSecondField_apply (p : M) (u v : TangentSpace I p) :
    Tensor.oneFormEquiv _ (Tensor.insert 0 u (extendedSecondField I h t p)) v =
      extendedSecond I h t p u v :=
  letI := tangent_finite I p
  Connection.External.insert_bilinear (extendedSecondLinear I h t p) u v

theorem extendedSecond_regular (ha : HasChartExtensions I I (id : M → M))
    (hs : SmoothScalar I t) (ht : ∀ p, clockSquare I g t p < 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    Coarea.RegularTensor I b ∞ (extendedSecondField I h t) := by
  letI := FiniteDimensional.complete ℝ E
  have hn := h.smooth_normal hs ht
  intro a x hx i j
  obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn hx
  obtain ⟨G,U,A⟩ := h.local_extension p a hp
  obtain ⟨Y,V,B⟩ := hn p a hp
  let W := U ∩ V
  have ho : IsOpen W := A.metric.isOpen.inter B.isOpen
  let P (v y : E) := v + G y v (Y y) • Y y
  let D (v y : E) := fderiv ℝ Y y (P v y) + christoffel G y (P v y) (Y y)
  have hG : ContDiffOn ℝ ∞ G W := A.metric.smooth.mono inter_subset_left
  have hY : ContDiffOn ℝ ∞ Y W := B.smooth.mono inter_subset_right
  have hP (v : E) : ContDiffOn ℝ ∞ (P v) W :=
    contDiffOn_const.add (((hG.clm_apply contDiffOn_const).clm_apply hY).smul hY)
  have hD (v : E) : ContDiffOn ℝ ∞ (D v) W :=
    ((hY.fderiv_of_isOpen ho (by simp)).clm_apply (hP v)).add
      (((A.metric.smooth_christoffel.mono inter_subset_left).clm_apply (hP v)).clm_apply hY)
  refine ⟨fun y => -G y (D (b (j 0)) y) (P (b (j 1)) y), W, ho, ⟨A.mem,B.mem⟩,
    ((hG.clm_apply (hD _)).clm_apply (hP _)).neg,?_⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hy.1
  let L := chartD I a q
  have hL : L.IsInvertible := chartD_invertible I hq
  have Aq : MetricRepresentative I g a q G U := ⟨hq,hy.2.1,A.metric,A.agrees⟩
  have Bq : VectorRepresentative I (normal I g t) a q Y V :=
    ⟨B.isOpen,hy.2.2,B.smooth,B.agrees⟩
  have proj (v : E) :
      P v (extChartAt I a q) = L (spatialProjection I g t q (L.inverse v)) := by
    have H := A.eval hq hy.2.1 (L.inverse v) (normal I g t q)
    rw [show chartD I a q = L from rfl, hL.self_apply_inverse] at H
    unfold P spatialProjection
    rw [B.eval hq hy.2.2, map_add, hL.self_apply_inverse, map_smul,H]
  have deriv (v : E) :
      D v (extChartAt I a q) = L (h.vectorDerivative (normal I g t) q
        (spatialProjection I g t q (L.inverse v))) := by
    unfold D
    rw [proj]
    exact (h.vectorDerivative_eval ha hn Aq Bq _).symm
  dsimp only [Coarea.tensorEntry]
  rw [(extChartAt I a).left_inv hq, extendedSecondField_value, extendedSecond,
    SmoothMetric.secondForm, deriv, proj]
  exact congrArg Neg.neg (A.eval hq hy.2.1 _ _)

end Curvature.Registration
