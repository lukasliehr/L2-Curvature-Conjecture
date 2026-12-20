import Curvature.Extension.Radial.Reconstruction
import Curvature.Extension.Radial.RayTests
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Strain identity for smooth fields

For `sc:ce-radial:profiles`, apply the array reconstruction to actual
Cartesian derivatives, with the leftmost direction outermost.
-/

open Finset Set
open scoped ContDiff

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev (directional)

private theorem third_swap {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x u v w : X) :
    directional [u, v, w] f x = directional [v, u, w] f x :=
  Sobolev.directional_perm (j := 3) isOpen_univ
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)).contDiffOn
    le_rfl (List.Perm.swap _ _ _) (mem_univ x)

private theorem third_swap_right {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x u v w : X) :
    directional [u, v, w] f x = directional [u, w, v] f x :=
  Sobolev.directional_perm (j := 3) isOpen_univ
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3)).contDiffOn
    le_rfl (.cons _ (.swap _ _ _)) (mem_univ x)

private theorem expand_left (f : X → ℝ) (x z u w : X) :
    directional [z, u, w] f x =
      ∑ l, z l * directional [basisVector l, u, w] f x := by
  let L := fderiv ℝ (directional [u, w] f) x
  change L z = ∑ l, z l * L (basisVector l)
  have he := congrArg L (Sobolev.sum_coord_axis z)
  rw [map_sum] at he
  simpa only [map_smul, smul_eq_mul, basisVector, Sobolev.axis] using he.symm

theorem third_expansion {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x z : X) :
    directional [z, z, z] f x = ∑ l, ∑ i, ∑ j, z l * z i * z j *
      directional [basisVector l, basisVector i, basisVector j] f x := by
  rw [expand_left]
  refine sum_congr rfl fun l _ => ?_
  rw [third_swap hf, expand_left, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [third_swap_right hf, third_swap hf, expand_left, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [third_swap_right hf, third_swap hf, third_swap_right hf]
  ring

private abbrev Entries := Spatial → Spatial → ℝ

private def projected (i j : Spatial) : Entries →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => project (Matrix.of M) i j
    map_add' := by
      intro A B
      simp only [project, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Pi.add_apply,
        sum_add_distrib]
      split <;> ring
    map_smul' := by
      intro t M
      simp only [project, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul, ← mul_sum]
      split <;> ring }

private def gradient (v : X → X) (x : X) : Entries := fun i j => jac v x i j

private theorem gradient_smooth {v : X → X} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (gradient v) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_pi.mpr fun j => partial₁_smooth (h := fun y => v y j) (by fun_prop) i

theorem strain_smooth {v : X → X} (hv : ContDiff ℝ ∞ v) (i j : Spatial) :
    ContDiff ℝ ∞ (fun x => strain v x i j) :=
  (projected i j).contDiff.comp (gradient_smooth hv)

private theorem second_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] ℝ) (x : X) (i j : Spatial) :
    partial₂ i j (fun t => L (f t)) x =
      L (directional [basisVector i, basisVector j] f x) := by
  have he : partial₁ j (fun t => L (f t)) = L ∘ directional [basisVector j] f := by
    funext y
    change fderiv ℝ (L ∘ f) y (basisVector j) = _
    rw [(L.hasFDerivAt.comp y ((hf.differentiable (by simp)) y).hasFDerivAt).fderiv]
    rfl
  have hd : Differentiable ℝ (directional [basisVector j] f) :=
    ((hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := basisVector j))).differentiable (by simp)
  rw [partial₂, he, partial₁, (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv]
  rfl

theorem third_from_strain {v : X → X} (hv : ContDiff ℝ ∞ v) (x z : X) (k : Spatial) :
    directional [z,z,z] (fun y => v y k) x = ∑ μ, ∑ ν, matrixPair (T z k μ ν)
      (Matrix.of fun i j => partial₂ μ ν (fun y => strain v y i j) x) := by
  let A : FourArray := fun l i => Matrix.of fun j k =>
    directional [basisVector l, basisVector i, basisVector j] (fun y => v y k) x
  let W : FourArray := fun μ ν => Matrix.of fun i j => partial₂ μ ν (fun y => strain v y i j) x
  have hc (j : Spatial) : ContDiff ℝ ∞ (fun y => v y j) := by fun_prop
  rw [third_expansion (hc k)]
  refine (reconstruct z k A W (fun l i j k => third_swap (hc k) x _ _ _)
    (fun l i j k => third_swap_right (hc k) x _ _ _) ?_).symm
  intro l i
  have he : Matrix.of (directional [basisVector l, basisVector i] (gradient v) x) = A l i := by
    ext a b
    let L : Entries →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spatial => ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spatial => Spatial → ℝ) a)
    exact (second_linear (gradient_smooth hv) L x l i).symm
  rw [← he]
  ext a b
  exact second_linear (gradient_smooth hv) (projected a b) x l i

end Curvature.Extension.Radial
