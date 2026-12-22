import Curvature.Optical.Massive.Lists.Fourier
import Curvature.Optical.Massive.Multiplier.Slices

/-!
# Real-linear maps commute with the real Fourier blocks

For `st:ff110-1:arrays` expand each output coordinate using one
orthonormal input basis. This argument never divides by a dimension
or the norm of the map.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff H scale project realProject)
open Sharp.Euclidean (component component_ae)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem component_ext (b : OrthonormalBasis ι ℝ V) {u v : L2Class 2 V}
    (h : ∀ i, component b i u = component b i v) : u = v := by
  apply Lp.ext
  have he (i) : ∀ᵐ x ∂volume, b.repr (u x) i = b.repr (v x) i := by
    have hu := component_ae b i u
    rw [h i] at hu
    exact (hu.symm.trans (component_ae b i v)).mono fun _ hx => Complex.ofReal_injective hx
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact b.repr.injective (PiLp.ext fun i => hx i)

theorem component_map (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ W)
    (D : V →L[ℝ] W) (u : L2Class 2 V) (k : κ) :
    component c k (D.compLpL 2 volume u) =
      ∑ i, (c.repr (D (b i)) k : ℂ) • component b i u := by
  let f (i) := (c.repr (D (b i)) k : ℂ) • component b i u
  have h (i) : ∀ᵐ x ∂volume, f i x = (c.repr (D (b i)) k : ℂ) * b.repr (u x) i := by
    filter_upwards [Lp.coeFn_smul (c.repr (D (b i)) k : ℂ) (component b i u),
      component_ae b i u] with x he hu
    unfold f
    rw [he,Pi.smul_apply,hu,smul_eq_mul]
  apply Lp.ext
  filter_upwards [component_ae c k (D.compLpL 2 volume u),D.coeFn_compLpL u,
    Lp.coeFn_finsetSum Finset.univ f,ae_all_iff.mpr h] with x hx hd hs ht
  change component c k _ x = (∑ i, f i) x
  rw [hx,hd,hs,Finset.sum_apply]
  simp only [ht]
  let L : V →L[ℝ] ℝ := ((EuclideanSpace.proj k).comp
    c.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp D
  change (L (u x) : ℂ) = ∑ i, (L (b i) : ℂ) * b.repr (u x) i
  conv_lhs => rw [← b.sum_repr (u x)]
  simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem project_map (C : Cutoff) (D : V →L[ℝ] W) (j : ℕ) (u : L2Class 2 V) :
    realProject C j (D.compLpL 2 volume u) = D.compLpL 2 volume (realProject C j u) := by
  let b := stdOrthonormalBasis ℝ V
  let c := stdOrthonormalBasis ℝ W
  apply component_ext c
  intro k
  rw [Sharp.MixedL4.component_project,component_map b c,component_map b c]
  simp only [map_sum,map_smul,Sharp.MixedL4.component_project]

theorem project_map_norm (C : Cutoff) (D : V →L[ℝ] W) (j : ℕ) (u : L2Class 2 V) :
    ‖realProject C j (D.compLpL 2 volume u)‖ ≤ ‖D‖ * ‖realProject C j u‖ := by
  rw [project_map]
  exact ((D.compLpL 2 volume).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (D.norm_compLpL_le) (norm_nonneg _))

end Curvature.Optical.Massive.Arrays
