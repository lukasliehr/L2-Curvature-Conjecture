import Curvature.Geometry.ObserverComparison.Vectors
import Curvature.DivCurl.Algebra

/-!
# The spatial hyperplane of an observer

For `st:fd034-2:boost-derivatives`, the spacelike vectors are taken
in the ambient tangent fibre. A frame need only be chosen at the
point in question. The estimates use the full ordered square sums.
-/

open Module
open scoped Real
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl Observer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An orthonormal basis of the observer's perpendicular hyperplane. -/
structure Frame (g : LinearMap.BilinForm ℝ V) (T : V) where
  e : Fin 3 → V
  symm : ∀ u v, g u v = g v u
  unit : g T T = -1
  normal : ∀ i, g (e i) T = 0
  ortho : ∀ i j, g (e i) (e j) = if i = j then 1 else 0
  expand : ∀ v, g v T = 0 → ∑ i, g v (e i) • e i = v

namespace Frame

variable {g : LinearMap.BilinForm ℝ V} {T : V} (b : Frame g T) {v w : V}

def ofLorentz (hs : ∀ u v, g u v = g v u)
    {c : Basis (Fin 4) ℝ V} (hc : LorentzFrame g c 0) : Frame g (c 0) where
  e i := c i.succ
  symm := hs
  unit := by simpa using hc 0 0
  normal i := by simp [hc _ _]
  ortho i j := by simp [hc _ _]
  expand v hv := by
    have he (i) : g v (c i) = c.repr v i := by
      rw [← hc.ortho.coord,form_apply,hv,mul_zero,zero_mul,add_zero]
    have h := c.sum_repr v
    rw [Fin.sum_univ_succ,← he 0,hv,zero_smul,zero_add] at h
    simpa only [he] using h

/-- Euclidean length of the spatial restriction of a covector. -/
def length (α : Dual ℝ V) : ℝ := arrayNorm fun i => α (b.e i)

/-- The signed second form when `D` is the derivative of the normal. -/
def second (D : V →ₗ[ℝ] V) : Block :=
  Matrix.of fun i j => -g (D (b.e i)) (b.e j)

theorem nonneg (α : Dual ℝ V) : 0 ≤ b.length α := Real.sqrt_nonneg _

theorem length_sq (α : Dual ℝ V) :
    b.length α ^ 2 = ∑ i, α (b.e i) ^ 2 := arrayNorm_sq _

theorem norm_sq (hv : g v T = 0) : ∑ i, g v (b.e i) ^ 2 = g v v := by
  have h := congrArg (g v) (b.expand v hv)
  simpa only [map_sum,map_smul,smul_eq_mul,sq] using h

theorem norm_eq (hv : g v T = 0) : arrayNorm (fun i => g v (b.e i)) = √(g v v) :=
  congrArg Real.sqrt (b.norm_sq hv)

theorem eval (hv : g v T = 0) (α : Dual ℝ V) :
    |α v| ≤ b.length α * √(g v v) := by
  have he : α v = ∑ i, α (b.e i) * g v (b.e i) := by
    conv_lhs => rw [← b.expand v hv]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (b.nonneg _) (Real.sqrt_nonneg _))
  rw [he,sq_abs,mul_pow,← b.norm_eq hv,arrayNorm_sq,b.length_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

include b in
theorem cauchy (hv : g v T = 0) (hw : g w T = 0) :
    |g v w| ≤ √(g v v) * √(g w w) := by
  have h := b.eval hw (g v)
  rw [length,b.norm_eq hv] at h
  exact h

theorem second_eval (D : V →ₗ[ℝ] V) (hv : g v T = 0) (hw : g w T = 0) :
    |g (D v) w| ≤ blockNorm (b.second D) * (√(g v v) * √(g w w)) := by
  let L : Block := Matrix.of fun i j => g v (b.e i) * g w (b.e j)
  have he : pair (b.second D) L = -g (D v) w := by
    conv_rhs => rw [← b.expand v hv,← b.expand w hw]
    simp only [pair,L,second,Matrix.of_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hl : blockNorm L = √(g v v) * √(g w w) := by
    rw [blockNorm_eq,← b.norm_eq hv,← b.norm_eq hw]
    exact arrayNorm_product (fun i => g v (b.e i)) (fun i => g w (b.e i))
  have h := pair_abs_le (b.second D) L
  rw [he,abs_neg,hl] at h
  exact h

/-- Projection parallel to the time axis. -/
def project (_b : Frame g T) (v : V) : V := v + g v T • T

theorem project_normal (v : V) : g (b.project v) T = 0 := by
  simp [project,b.unit]

theorem project_sq (v : V) : g (b.project v) (b.project v) = g v v + g v T ^ 2 := by
  rw [project,map_add g,map_smul g,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_add,map_smul,map_smul,b.unit,b.symm T v]
  simp only [smul_eq_mul]
  ring

theorem project_pair (hv : g v T = 0) (w : V) : g v (b.project w) = g v w := by
  simp [project,hv]

end Frame
end Curvature.Registration.Boost
