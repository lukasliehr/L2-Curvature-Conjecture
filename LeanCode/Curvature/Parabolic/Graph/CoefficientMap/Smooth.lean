import Curvature.Parabolic.Graph.CoefficientMap.Basic

/-!
# Smooth graph coefficients on the nonsingular locus

The two determinant tests are independent. The square root is
differentiated only where its radicand is strictly positive.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (Mat form form_apply coord)
open Sobolev (Domain)

variable {n : ℕ} {z : Input}

private def matrixOf (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem matrix_smooth {A : Input → Mat n}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) : ContDiffAt ℝ ∞ A z :=
  (matrixOf n).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j)

theorem inv_smooth {A : Input → Mat n} (h : ContDiffAt ℝ ∞ A z) (hu : (A z).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => (A w)⁻¹) z := by
  have he := (A z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hu)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ he.unit).comp z h

theorem form_smooth {A : Input → Mat n} {u v : Input → Domain n}
    (h : ContDiffAt ℝ ∞ A z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun w => form (A w) (u w) (v w)) z := by
  simp only [form_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z h).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hu).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z hv))

theorem q_smooth : ContDiff ℝ ∞ (fun w => q (P w)) :=
  pointMap.contDiff.comp (P.contDiff.neg.prodMk contDiff_const)

theorem X_smooth (i : Fin 2) : ContDiff ℝ ∞ (fun w => X (P w) i) :=
  pointMap.contDiff.comp
    (contDiff_const.prodMk ((EuclideanSpace.proj i).contDiff.comp P.contDiff))

theorem gram_smooth : ContDiff ℝ ∞ gram := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  exact matrix_smooth fun i j =>
    form_smooth G.contDiff.contDiffAt (X_smooth i).contDiffAt (X_smooth j).contDiffAt

theorem radicand_smooth (hu : (G z).det ≠ 0) : ContDiffAt ℝ ∞ radicand z :=
  form_smooth (inv_smooth G.contDiff.contDiffAt hu) q_smooth.contDiffAt q_smooth.contDiffAt

theorem open_V : IsOpen V := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hg,hγ,hq⟩
  have hc : Continuous (fun w => (G w).det) := G.continuous.matrix_det
  have hb : Continuous (fun w => (gram w).det) := gram_smooth.continuous.matrix_det
  exact ((hc.continuousAt.eventually_ne hg).and
    ((hb.continuousAt.eventually_ne hγ).and
      ((radicand_smooth hg).continuousAt.eventually (lt_mem_nhds hq))))

theorem W_smooth (hz : z ∈ V) : ContDiffAt ℝ ∞ (fun w => W (G w) (P w)) z :=
  (radicand_smooth hz.1).sqrt hz.2.2.ne'

theorem N_smooth (hz : z ∈ V) : ContDiffAt ℝ ∞ (fun w => N (G w) (P w)) z := by
  refine ((W_smooth hz).inv (Real.sqrt_pos.mpr hz.2.2).ne').smul ?_
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ ∞ (fun w => ∑ j, (G w)⁻¹ i j * q (P w) j) z
  exact ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z (inv_smooth G.contDiff.contDiffAt hz.1)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z q_smooth.contDiffAt)

theorem symbol_smooth (hz : z ∈ V) (a i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun w => RicciCoordinates.G (G w)⁻¹ (D w) a i j) z := by
  have hh (i j k : Fin 3) : ContDiffAt ℝ ∞ (fun w => D w i j k) z :=
    (coord j k).contDiff.contDiffAt.comp z (matrix (.inl i)).contDiff.contDiffAt
  unfold RicciCoordinates.G RicciCoordinates.L
  exact contDiffAt_const.mul (ContDiffAt.sum fun m _ =>
    ((coord a m).contDiff.contDiffAt.comp z (inv_smooth G.contDiff.contDiffAt hz.1)).mul
      (((hh i j m).add (hh j i m)).sub (hh m i j)))

theorem C_smooth (hz : z ∈ V) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun w => C (G w) (D w) (P w) i j) z := by
  have h (r : Fin 2) (a : Fin 3) : ContDiffAt ℝ ∞ (fun w => X (P w) r a) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp z (X_smooth r).contDiffAt
  refine q_smooth.contDiffAt.inner ℝ ?_
  apply (contDiffAt_piLp 2).mpr
  intro a
  change ContDiffAt ℝ ∞ (fun w => ∑ l, ∑ m, RicciCoordinates.G (G w)⁻¹ (D w) a l m * X (P w) i l * X (P w) j m) z
  exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
    (((symbol_smooth hz a l m).mul (h i l)).mul (h j m))

theorem B_smooth (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (fun w => B (G w) (D w) (K w) (P w)) z := by
  have hi := inv_smooth gram_smooth.contDiffAt hz.2.1
  refine ContDiffAt.add ?_ ((W_smooth hz).mul
    (contDiffAt_const.add (form_smooth K.contDiff.contDiffAt (N_smooth hz) (N_smooth hz))))
  unfold trace
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z hi).mul (C_smooth hz i j)

theorem coeff_smooth : ContDiffOn ℝ ∞ coeff V := by
  have hh : ContDiffOn ℝ ∞ raw V := open_V.contDiffOn_iff.mpr fun z hz =>
    pair.contDiff.contDiffAt.comp z (((inv_smooth gram_smooth.contDiffAt hz.2.1).sub
      contDiffAt_const).prodMk ((B_smooth hz).sub contDiffAt_const))
  exact hh.congr fun z hz => indicator_of_mem hz _

end Curvature.Parabolic.Graph.Coefficient
