import Curvature.Initial.RowForms.Bound
import Curvature.Initial.RowFields.Metric
import Curvature.Initial.RowHolder
import Curvature.Initial.SelectedTheta.Identity

/-!
# The two connection corrections in a Cartesian form

Use the Christoffel field of (G4) for each lower index. The
identity and its L² estimate work in either direction, for a
single second form or for a divided difference.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open ForcedStrip.Low (symbolLength symbols)
open RowFields (regular)

abbrev Tensor := Ambient → Chart.Form Ambient

def coord (T : Tensor) (i j : Fin 3) (x : Ambient) := T x (axis i) (axis j)
def ordinary (T : Tensor) (i j k : Fin 3) (x : Ambient) :=
  fderiv ℝ (coord T j k) x (axis i)

theorem coord_smooth {T : Tensor} (ht : ContDiff ℝ ∞ T) (i j : Fin 3) :
    ContDiff ℝ ∞ (coord T i j) :=
  (ht.clm_apply contDiff_const).clm_apply contDiff_const

theorem ordinary_smooth {T : Tensor} (ht : ContDiff ℝ ∞ T) (i j k : Fin 3) :
    ContDiff ℝ ∞ (ordinary T i j k) :=
  ((coord_smooth ht j k).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    contDiff_const

variable (P : Pair)

def symbol (i j k : Fin 3) (x : Ambient) := P.G.metric.Γ x (axis i) (axis j) k
def cov (T : Tensor) (i j k : Fin 3) (x : Ambient) :=
  Chart.formD P.G.metric.dot T x (axis i) (axis j) (axis k)
def correction (T : Tensor) (i j k : Fin 3) :=
  (∑ l, symbol P i j l * coord T l k) + ∑ l, symbol P i k l * coord T j l

theorem symbol_continuous (i j k : Fin 3) : Continuous (symbol P i j k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    ((((SelectedTheta.christoffel (regular P)).continuous).clm_apply continuous_const).clm_apply
      continuous_const)

theorem symbol_four (i j k : Fin 3) :
    eLpNorm (symbol P i j k) 4 volume ≤ ENNReal.ofReal (2 * P.C₁ * P.ε) := by
  refine le_trans (eLpNorm_mono ?_) (RowFields.gamma P)
  intro x
  have he : symbol P i j k x = symbols P.G.g x (k,i,j) :=
    (RicciCoordinates.Γ_chart P.G.metric.metric₂ P.metric_smooth.contDiffOn
      (mem_univ x) k i j).symm
  rw [he,symbolLength,Real.norm_of_nonneg (norm_nonneg _)]
  exact PiLp.norm_apply_le _ _

theorem connection_eq {T : Tensor} (ht : ContDiff ℝ ∞ T) (i j k : Fin 3) :
    cov P T i j k = ordinary T i j k - correction P T i j k := by
  funext x
  have hd := ht.differentiable (by simp) x
  have he : fderiv ℝ (coord T j k) x (axis i) =
      fderiv ℝ T x (axis i) (axis j) (axis k) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd.hasFDerivAt
      (axis j)) (axis k)).fderiv _
  rw [cov,Chart.formD_apply hd,Pi.sub_apply,ordinary,he]
  refine congrArg (_ - ·) ?_
  have h₁ : T x (P.G.metric.Γ x (axis i) (axis j)) (axis k) =
      ∑ l, symbol P i j l x * coord T l k x := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (P.G.metric.Γ x (axis i) (axis j))]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,symbol,coord]
  have h₂ : T x (axis j) (P.G.metric.Γ x (axis i) (axis k)) =
      ∑ l, symbol P i k l x * coord T j l x := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (P.G.metric.Γ x (axis i) (axis k))]
    simp only [map_sum,map_smul,smul_eq_mul,symbol,coord]
  simp only [correction,Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
  exact congrArg₂ (· + ·) h₁ h₂

private theorem slot {a b : Fin 3} {v : Fin 3 → Ambient → ℝ} {M : ℝ}
    (hc : ∀ i, Continuous (v i))
    (hf : ∀ i, eLpNorm (v i) 4 volume ≤ ENNReal.ofReal M) :
    eLpNorm (∑ i, symbol P a b i * v i) 2 volume ≤
      ENNReal.ofReal (3 * (2 * P.C₁ * P.ε * M)) := by
  have he (i : Fin 3) : eLpNorm (symbol P a b i * v i) 2 volume ≤
      ENNReal.ofReal (2 * P.C₁ * P.ε * M) := by
    have hc₁ := P.C₁_ge
    have hε := P.ε_pos
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * P.C₁ * P.ε by positivity)]
    exact (RowHolder.four (symbol_continuous P a b i).aestronglyMeasurable
      (hc i).aestronglyMeasurable (.of_forall fun x => (norm_mul _ _).le)).trans
        (mul_le_mul' (symbol_four P a b i) (hf i))
  refine (eLpNorm_sum_le (s := Finset.univ) (fun i _ =>
    ((symbol_continuous P a b i).mul (hc i)).aestronglyMeasurable)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp

private theorem smooth_sum {f : Fin 3 → Ambient → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (∑ i, f i) := by
  change Continuous (fun x => (∑ i, f i) x)
  simp only [Finset.sum_apply]
  exact continuous_finsetSum _ fun i _ => hf i

theorem correction_continuous {T : Tensor} (ht : ContDiff ℝ ∞ T) (i j k : Fin 3) :
    Continuous (correction P T i j k) :=
  (smooth_sum fun l =>
    (symbol_continuous P i j l).mul (coord_smooth ht l k).continuous).add
      (smooth_sum fun l =>
        (symbol_continuous P i k l).mul (coord_smooth ht j l).continuous)

theorem cov_continuous {T : Tensor} (ht : ContDiff ℝ ∞ T) (i j k : Fin 3) :
    Continuous (cov P T i j k) := by
  rw [connection_eq P ht]
  exact (ordinary_smooth ht i j k).continuous.sub (correction_continuous P ht i j k)

theorem correction_bound {T : Tensor} (ht : ContDiff ℝ ∞ T) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ a b, eLpNorm (coord T a b) 4 volume ≤ ENNReal.ofReal (M * P.ε))
    (i j k : Fin 3) :
    eLpNorm (correction P T i j k) 2 volume ≤ ENNReal.ofReal (12 * P.C₁ * M * P.ε) := by
  have hu := slot P (a := i) (b := j) (v := fun l => coord T l k)
    (fun l => (coord_smooth ht l k).continuous) (fun l => hf l k)
  have hv := slot P (a := i) (b := k) (v := fun l => coord T j l)
    (fun l => (coord_smooth ht j l).continuous) (fun l => hf j l)
  have hc := P.C₁_ge
  have he := P.ε_pos
  refine (eLpNorm_add_le (smooth_sum fun l =>
    (symbol_continuous P i j l).mul (coord_smooth ht l k).continuous).aestronglyMeasurable
    (smooth_sum fun l =>
      (symbol_continuous P i k l).mul (coord_smooth ht j l).continuous).aestronglyMeasurable
        (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ((add_le_add hu hv).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := 12 * P.C₁ * M * P.ε ^ 2) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left he.le P.ε_le)
    (by positivity)

end Curvature.Initial.RowForms
