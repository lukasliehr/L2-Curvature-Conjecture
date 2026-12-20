import Curvature.Hypersurface.Curvature
import Curvature.Hypersurface.Trace

/-!
# Differentiating the trace and contracting Codazzi

In Proposition 10.37 (`sc:geometry:gauss-codazzi`) the trace of the
covariant derivative is the ordinary derivative of the mean curvature.
In local coordinates, the two extra terms in the derivative of the
shape operator form a commutator and have cancelling traces.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hypersurface.Slice

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F) {x : E}

def shapeDerivative (x : E) : Lin E (Lin E E) :=
  let L := ContinuousLinearMap.compL ℝ E E E
  fderiv ℝ s.shape x + (L.flip (s.shape x)).comp (christoffel s.h x) -
    (L (s.shape x)).comp (christoffel s.h x)

theorem shapeDerivative_apply (x u v : E) :
    s.shapeDerivative x u v = fderiv ℝ s.shape x u v +
      christoffel s.h x u (s.shape x v) - s.shape x (christoffel s.h x u v) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def divergence (x v : E) : ℝ := traceL ((s.shapeDerivative x).flip v)

theorem shapeDerivative_lower (hx : x ∈ s.U) (u v w : E) :
    s.h x (s.shapeDerivative x u v) w = s.db x u v w := by
  have hm := s.metric.isOpen.mem_nhds hx
  have hg := ((s.metric.smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hb := ((s.smooth_b.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hB := ((s.smooth_shape.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have h := hasFDerivAt_unique_on (s.metric.isOpen.uniqueDiffOn x hx) hx
    (hasFDerivAt_eval (hg.clm_apply (hasFDerivAt_eval hB v)) w)
    (hasFDerivAt_eval (hasFDerivAt_eval hb v) w) (fun _ hy => s.shape_lower hy v w)
  have he : s.h x (fderiv ℝ s.shape x u v) w + fderiv ℝ s.h x u (s.shape x v) w =
      fderiv ℝ s.b x u v w := DFunLike.congr_fun h u
  rw [s.metric.compatible hx, s.shape_lower hx] at he
  rw [shapeDerivative_apply, map_sub, map_add, sub_apply, add_apply, s.shape_lower hx, db]
  linarith only [he]

theorem derivative_mean (hx : x ∈ s.U) (u : E) :
    fderiv ℝ s.mean x u = traceL (s.shapeDerivative x u) := by
  have hd := ((s.smooth_shape.contDiffAt
    (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ s.mean x u = traceL (fderiv ℝ s.shape x u) :=
    DFunLike.congr_fun ((traceL (E := E)).hasFDerivAt.comp x hd).fderiv u
  let G := christoffel s.h x u
  have ht : traceL (G.comp (s.shape x)) = traceL ((s.shape x).comp G) :=
    LinearMap.trace_comp_comm' (s.shape x).toLinearMap G.toLinearMap
  rw [he]
  change _ = traceL (fderiv ℝ s.shape x u + G.comp (s.shape x) - (s.shape x).comp G)
  rw [map_sub, map_add, ht, add_sub_cancel_right]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem divergence_eq_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (v : E) :
    s.divergence x v = ∑ i, s.db x (e i) (e i) v := by
  have ho : Observer.OrthoFrame (s.h x).toBilinForm e := he
  rw [divergence, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ho.coord, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.flip_apply,
    s.shapeDerivative_lower hx, s.db_symm hx]

theorem dmean_eq_sum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (v : E) :
    fderiv ℝ s.mean x v = ∑ i, s.db x v (e i) (e i) := by
  have ho : Observer.OrthoFrame (s.h x).toBilinForm e := he
  rw [s.derivative_mean hx, traceL_eq_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ho.coord, ContinuousLinearMap.toBilinForm_apply, s.shapeDerivative_lower hx]

theorem momentum (hx : x ∈ s.U) (e : Basis ι ℝ E)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) (v : E) :
    s.divergence x v - fderiv ℝ s.mean x v =
      s.ε * ricci s.g (s.L x) (s.N x) (s.L v) := by
  rw [s.divergence_eq_sum hx e he, s.dmean_eq_sum hx e he,
    s.ricci_normal hx e he (s.codazzi hx), ← mul_assoc, s.sign, one_mul]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => s.db_symm hx (e i) (e i) v)

theorem signed_ricci (hx : x ∈ s.U) (v w : E) :
    ricci s.h x v w = ricci s.g (s.L x) (s.L v) (s.L w) - s.ε * s.electric x v w +
      s.ε * (s.mean x * s.b x v w - s.b x v (s.shape x w)) :=
  s.ricci_formula hx (s.b_symm hx) (s.gauss hx) v w

theorem signed_scalar (hx : x ∈ s.U) :
    scalarCurvature s.h x - s.ε * (s.mean x ^ 2 - s.normSq x) =
      scalarCurvature s.g (s.L x) - 2 * s.ε * ricci s.g (s.L x) (s.N x) (s.N x) :=
  s.scalar_formula hx (s.b_symm hx) (s.gauss hx)

end Curvature.Hypersurface.Slice
