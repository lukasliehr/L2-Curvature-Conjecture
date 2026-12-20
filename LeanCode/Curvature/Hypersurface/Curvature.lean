import Curvature.Hypersurface.Regularity

/-!
# Signed Gauss and Codazzi identities

Lemma 10.35 (`st:fm010-4:signed-gauss`). The differentiated splitting
formula is an equality of actual Fréchet derivatives of the two systems
of Christoffel coefficients. Its tangential and normal pairings yield
the curvature and covariant derivative terms in the stated slot order.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hypersurface.Slice

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (s : Slice E F) {x : E}

theorem derivative_splitting (hx : x ∈ s.U) (u v w : E) :
    fderiv ℝ (christoffel s.g) (s.L x) (s.L u) (s.L v) (s.L w) =
      s.L (fderiv ℝ (christoffel s.h) x u v w) -
        (s.b x v w • fderiv ℝ s.N x u + fderiv ℝ s.b x u v w • s.N x) := by
  have hm := s.metric.isOpen.mem_nhds hx
  have ha := ((s.ambient.smooth_christoffel.contDiffAt
    (s.ambient.isOpen.mem_nhds (s.maps hx))).differentiableAt (by simp)).hasFDerivAt.comp x
      s.L.hasFDerivAt
  have hi := ((s.metric.smooth_christoffel.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hb := ((s.smooth_b.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have hn := ((s.smooth.contDiffAt hm).differentiableAt (by simp)).hasFDerivAt
  have lhs := hasFDerivAt_eval (hasFDerivAt_eval ha (s.L v)) (s.L w)
  have rhs := (s.L.hasFDerivAt.comp x (hasFDerivAt_eval (hasFDerivAt_eval hi v) w)).sub
    ((hasFDerivAt_eval (hasFDerivAt_eval hb v) w).smul hn)
  have he := hasFDerivAt_unique_on (s.metric.isOpen.uniqueDiffOn x hx) hx lhs rhs
    (fun _ hy => s.split_christoffel hy v w)
  exact DFunLike.congr_fun he u

/-- A single iterated derivative before antisymmetrizing in the first two slots. -/
theorem second_splitting (hx : x ∈ s.U) (u v w : E) :
    fderiv ℝ (christoffel s.g) (s.L x) (s.L u) (s.L v) (s.L w) +
      christoffel s.g (s.L x) (s.L u) (christoffel s.g (s.L x) (s.L v) (s.L w)) =
    s.L (fderiv ℝ (christoffel s.h) x u v w + christoffel s.h x u (christoffel s.h x v w)) -
      s.b x v w • s.normalD x u -
      (s.b x u (christoffel s.h x v w) + fderiv ℝ s.b x u v w) • s.N x := by
  rw [s.derivative_splitting hx, s.split_christoffel hx v w, map_sub, map_smul,
    s.split_christoffel hx u, normalD_apply, along, map_add, smul_add, add_smul]
  abel

theorem curvature_split (hx : x ∈ s.U) (u v w : E) :
    curvatureOp (christoffel s.g) (s.L x) (s.L u) (s.L v) (s.L w) =
      s.L (curvatureOp (christoffel s.h) x u v w) -
      s.b x v w • s.normalD x u + s.b x u w • s.normalD x v -
      (s.db x u v w - s.db x v u w) • s.N x := by
  rw [curvatureOp_apply, curvatureOp_apply, s.second_splitting hx, s.second_splitting hx,
    db, db, s.metric.christoffel_symm hx v u, map_sub]
  simp only [add_smul, sub_smul]
  abel

/-- The order of the four slots is `g(R(u,v)w,z)`. -/
theorem gauss (hx : x ∈ s.U) (u v z w : E) :
    curvatureValue s.g (s.L x) (s.L u) (s.L v) (s.L z) (s.L w) =
      curvatureValue s.h x u v z w -
        s.ε * (s.b x u z * s.b x v w - s.b x u w * s.b x v z) := by
  rw [curvatureValue, s.curvature_split hx, s.split_normal hx, s.split_normal hx]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    s.normal x hx, ← s.induced x hx, s.shape_lower hx, curvatureValue]
  ring

theorem codazzi (hx : x ∈ s.U) (u v z : E) :
    curvatureValue s.g (s.L x) (s.L u) (s.L v) (s.L z) (s.N x) =
      s.ε * (s.db x u v z - s.db x v u z) := by
  rw [s.ambient.curvatureValue_swap_last (s.maps hx), curvatureValue, s.curvature_split hx]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    s.normalD_orthogonal hx, s.normal_right hx, s.unit x hx]
  ring

omit [FiniteDimensional ℝ E] in
theorem db_symm (hx : x ∈ s.U) (u v w : E) : s.db x u v w = s.db x u w v := by
  have hd := ((s.smooth_b.contDiffAt (s.metric.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have he := hasFDerivAt_unique_on (s.metric.isOpen.uniqueDiffOn x hx) hx
    (hasFDerivAt_eval (hasFDerivAt_eval hd v) w) (hasFDerivAt_eval (hasFDerivAt_eval hd w) v)
    (fun _ hy => s.b_symm hy v w)
  have h : fderiv ℝ s.b x u v w = fderiv ℝ s.b x u w v := DFunLike.congr_fun he u
  rw [db, db, h, s.b_symm hx _ w, s.b_symm hx v]
  ring

end Curvature.Hypersurface.Slice
