import Curvature.Optical.Cylinder.Graph
import Curvature.Optical.Estimates.Ordinary

/-!
# A compact adjoint test for the principal part of the cap gradient

All density derivatives occur on a compact support. No bound on
the metric or its derivatives at spatial infinity is required.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Sharp (X)
open Sobolev (axis)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)

theorem area_integral {r : ℝ} (hr : r ∈ Icc 0 s) (f : X → ℝ) :
    (∫ x, f x ∂A.area r) = ∫ x, A.J (r,x) * f x := by
  rw [area,integral_withDensity_eq_integral_toReal_smul
    (A.J_section hr).continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (A.J_pos (z := (r,x)) ⟨hr,trivial⟩).le,smul_eq_mul]

def probe (φ : X → ℝ) (i j : Fin 2) (x : X) :=
  A.J (0,x) * φ x * A.axes (0,x) i j

def adjointTest (φ : X → ℝ) (i : Fin 2) (x : X) :=
  -(∑ j, fderiv ℝ (A.probe φ i j) x (axis j)) / A.J (0,x)

variable {φ : X → ℝ}

theorem probe_smooth (hd : ContDiff ℝ ∞ φ) (i j : Fin 2) :
    ContDiff ℝ ∞ (A.probe φ i j) := by
  have ht := left_mem_Icc.mpr A.time.1.le
  exact ((A.J_section ht).mul hd).mul
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp (A.axes_section ht i))

theorem probe_compact (hc : HasCompactSupport φ) (i j : Fin 2) :
    HasCompactSupport (A.probe φ i j) :=
  HasCompactSupport.intro hc fun x hx => by
    rw [probe,image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]

theorem adjointTest_smooth (hd : ContDiff ℝ ∞ φ) (i : Fin 2) :
    ContDiff ℝ ∞ (A.adjointTest φ i) := by
  have ht := left_mem_Icc.mpr A.time.1.le
  exact (ContDiff.sum (fun j _ => ((A.probe_smooth hd i j).fderiv_right
    (by simp)).clm_apply (contDiff_const (c := axis j)))).neg.div (A.J_section ht)
      (fun x => (A.J_pos (z := (0,x)) ⟨ht,trivial⟩).ne')

theorem adjointTest_compact (hc : HasCompactSupport φ) (i : Fin 2) :
    HasCompactSupport (A.adjointTest φ i) := by
  refine HasCompactSupport.intro (K := tsupport φ) hc fun x hx => ?_
  have h (j : Fin 2) : A.probe φ i j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [probe,show φ y = 0 from hy]
  simp only [adjointTest,fun j => (h j).fderiv_eq (𝕜 := ℝ),fderiv_const_apply,zero_apply,
    Finset.sum_const_zero,neg_zero,zero_div]

theorem axis_parts (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 2)
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∫ x, φ x * fderiv ℝ f x (A.axes (0,x) i) ∂A.area 0) =
      ∫ x, A.adjointTest φ i x * f x ∂A.area 0 := by
  have ht := left_mem_Icc.mpr A.time.1.le
  have ha (j : Fin 2) : Integrable (fun x => A.probe φ i j x * fderiv ℝ f x (axis j)) :=
    ((A.probe_smooth hd i j).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (A.probe_compact hc i j).mul_right
  have hb (j : Fin 2) : Integrable (fun x => fderiv ℝ (A.probe φ i j) x (axis j) * f x) :=
    ((((A.probe_smooth hd i j).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hk.mul_left
  have hp (j : Fin 2) := Ordinary.by_parts (u := A.probe φ i j) (φ := f) (axis j)
    (fun x _ => (A.probe_smooth hd i j).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
    (((A.probe_smooth hd i j).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hk.mul_left) (hb j) (ha j)
  have he (x : X) : A.J (0,x) * (φ x * fderiv ℝ f x (A.axes (0,x) i)) =
      ∑ j, A.probe φ i j x * fderiv ℝ f x (axis j) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (A.axes (0,x) i),map_sum]
    simp only [map_smul,smul_eq_mul,Finset.mul_sum,probe,mul_assoc]
  have hw (x : X) : A.J (0,x) * (A.adjointTest φ i x * f x) =
      -(∑ j, fderiv ℝ (A.probe φ i j) x (axis j) * f x) := by
    rw [adjointTest,← mul_assoc,mul_div_cancel₀ _ (A.J_pos (z := (0,x)) ⟨ht,trivial⟩).ne',
      neg_mul,Finset.sum_mul]
  rw [A.area_integral ht,A.area_integral ht]
  simp_rw [he,hw]
  rw [integral_finsetSum _ (fun j _ => ha j),integral_neg,integral_finsetSum _ (fun j _ => hb j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hp j

end Curvature.Optical.Cylinder.Data
