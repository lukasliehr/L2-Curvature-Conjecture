import Curvature.Initial.HorizontalTensor.Comparison
import Curvature.Initial.HorizontalTensor.Scalar
import Curvature.Initial.HorizontalCalculus.Embeddings.Component

/-!
# Uniform product bounds for the connection term

The individual supremum bound is used for finiteness alone.
All quantitative bounds use the two uniform integral estimates
of the connection on this slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open HorizontalCalculus (smooth_pull to_volume)
open HorizontalCalculus.Component (h_le)
open Norms (length_sq)
variable {u : ComplexField r t}

include h

theorem field_continuous (hu : SmoothRow F w s u) :
    Continuous (field g F w s u) := by
  let X := fun y => F.X w (s,y)
  have he (f : ℂ → ℝ) (hf : Continuous f) :
      Continuous (fun y => Norms.magnitude g (part f u) (X y) ^ 2) := by
    simp only [Norms.magnitude,length_sq (h.metric _),dotProduct,Matrix.mulVec,
      Norms.matrix_apply,part]
    have hv (j : Slot r t) : Continuous (fun y => f (u j (X y))) :=
      hf.comp ((hu j).pull_continuous h.time)
    refine continuous_finsetSum _ fun i _ => (hv i).mul (continuous_finsetSum _ fun j _ =>
      Continuous.mul ?_ (hv j))
    exact (continuous_finsetProd _ fun _ _ => (h.lower _ _).1.continuous).mul
      (continuous_finsetProd _ fun _ _ => (h.upper _ _).1.continuous)
  exact ((he _ Complex.continuous_re).add (he _ Complex.continuous_im)).sqrt

theorem residual_measurable (hu : SmoothRow F w s u) :
    AEStronglyMeasurable (residual g F w s u) volume :=
  h.connection.1.mul (field_continuous h hu).aestronglyMeasurable

theorem field_le (u : ComplexField r t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (field g F w s u) p volume ≤ 4 * lpRow F g w s p u :=
  to_volume h hp _

theorem columns_bound (u : ComplexField r t) :
    eLpNorm (columns g F w s u) 2 volume ≤
      4 * columnNorm F g w s (derivativeColumns F g w u) :=
  to_volume h (by norm_num) _

theorem residual_sup (u : ComplexField r t) :
    eLpNorm (residual g F w s u) 2 volume ≤
      ENNReal.ofReal C * (4 * lpRow F g w s ⊤ u) := by
  have he := eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (field g F w s u) h.connection.1
  have hs : C * ε ≤ C := mul_le_of_le_one_right (zero_le_one.trans h.one) h.small.2
  exact he.trans (mul_le_mul' (h.connection₂.trans (ENNReal.ofReal_le_ofReal hs))
    (field_le h u le_top))

theorem residual_finite (hu : SmoothRow F w s u) (hf : lpRow F g w s 2 u < ⊤) :
    eLpNorm (residual g F w s u) 2 volume < ⊤ := by
  have he := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := volume) 2
    (field_continuous h hu).aestronglyMeasurable (symbols g F w s)
  exact he.trans_lt (ENNReal.mul_lt_top h.connection.2 ((field_le h u (by norm_num)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hf)))

theorem residual_four (hu : SmoothRow F w s u) :
    eLpNorm (residual g F w s u) 2 volume ≤ ENNReal.ofReal C * (4 * lpRow F g w s 4 u) := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hs : C * ε ≤ C := mul_le_of_le_one_right (zero_le_one.trans h.one) h.small.2
  have he := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    (field_continuous h hu).aestronglyMeasurable h.connection.1
  exact he.trans (mul_le_mul' (h.connection₄.trans (ENNReal.ofReal_le_ofReal hs))
    (field_le h u (by norm_num)))

theorem grad_continuous (hu : SmoothRow F w s u) (I : Slot r t) :
    Continuous (gradient F w s u I) :=
  Sobolev.classicalGradient_continuous ((smooth_pull h (hu I)).of_le (by simp))

theorem sum_continuous (hu : SmoothRow F w s u) :
    Continuous (gradientSum F w s u) :=
  continuous_finsetSum _ fun i _ => (grad_continuous h hu i).norm

theorem sum_gradient (hu : SmoothRow F w s u) (hm : hRow F w s 1 u < ⊤) :
    eLpNorm (gradientSum F w s u) 2 volume ≤ hRow F w s 1 u := by
  let G (i : Slot r t) := fun y => ‖gradient F w s u i y‖
  have he := eLpNorm_sum_le (μ := volume) (f := G) (s := Finset.univ)
    (fun i _ => (grad_continuous h hu i).norm.aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hg : gradientSum F w s u = ∑ i, G i := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [hg]
  refine he.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show G i = (fun y => ‖gradient F w s u i y‖) from rfl,eLpNorm_norm]
  exact scalar_derivative ((smooth_pull h (hu i)).of_le (by simp)) ((h_le u F w s 1 i).trans_lt hm)

end Curvature.Initial.HorizontalTensor
