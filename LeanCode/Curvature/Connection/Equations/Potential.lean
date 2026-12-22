import Curvature.Connection.Equations.Current
import Curvature.Connection.Equations.OneForms

/-!
# Scalarization and the potential equation

Lemma `st:connection:potential`. The wave operator on the pairing of a
one-form with a vector field follows from two applications of the product
rule. The remaining parts are the identities of the frame algebra, evaluated
at a point. They apply to every matrix entry, since the connection never
acts on the two matrix indices.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

open Tensor

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {X Y : ∀ p : M, TangentSpace I p}
    {η : ∀ p : M, Dual ℝ (TangentSpace I p)}

local notation "B" => finBasis ℝ E

/-- The external derivative of a real one-form, evaluated on fields. -/
def covReal (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (X Y : ∀ p : M, TangentSpace I p)
    (p : M) : ℝ :=
  D I X (fun q => η q (Y q)) p - η p (C.metric.vectorDerivative Y p (X p))

/-- The external derivative of a real one-form in one direction, as a one-form. -/
def alongOne (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (X : ∀ p : M, TangentSpace I p) (p : M) :
    Dual ℝ (TangentSpace I p) :=
  oneFormEquiv _ (Cap.along C.atlas g B X (External.one I η) p)

/-- The second derivative of a field along itself in the frame, traced. -/
def boxField (X : ∀ p : M, TangentSpace I p) (p : M) : TangentSpace I p :=
  ∑ μ : Fin 4, sign μ •
    (C.metric.vectorDerivative (fun q => C.metric.vectorDerivative X q (C.e μ q)) p (C.e μ p) -
      C.metric.vectorDerivative X p (C.metric.vectorDerivative (C.e μ) p (C.e μ p)))

/-- A one-form with smooth frame components is smooth on smooth fields. -/
theorem smooth_pairing (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q)) (hY : SmoothField I Y) :
    SmoothScalar I fun q => η q (Y q) := by
  have he : (fun q => η q (Y q)) =
      fun q => ∑ i : Fin 4, sign i * g q (Y q) (C.e i q) * η q (C.e i q) := funext fun q => by
    conv_lhs => rw [C.decompose q (Y q), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [he]
  exact SmoothScalar.sum _ fun i => ((SmoothScalar.constant (sign i)).mul
    (C.metric.smooth_pair hY (C.smooth i))).mul (hη i)

theorem alongOne_apply (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q))
    (X : ∀ p : M, TangentSpace I p) (hY : SmoothField I Y) (p : M) :
    C.alongOne η X p (Y p) = C.covReal η X Y p := by
  have h := External.one_deriv C.atlas C.metric.toSmoothMetric
    (Cap.chosen C.atlas C.metric.toSmoothMetric (External.regular_one C.metric.toSmoothMetric
      C.e sign C.smooth C.decompose B η hη) p) X hY
  simp only [External.one, LinearEquiv.apply_symm_apply] at h
  exact h

theorem smooth_alongOne (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q)) (hX : SmoothField I X)
    (i : Fin 4) : SmoothScalar I fun q => C.alongOne η X q (C.e i q) := by
  have he : (fun q => C.alongOne η X q (C.e i q)) = C.covReal η X (C.e i) :=
    funext fun q => C.alongOne_apply hη X (Y := C.e i) (C.smooth i) q
  rw [he]
  exact ((hη i).directional hX).sub (C.smooth_pairing hη
    (C.metric.smooth_vectorDerivative C.atlas hX (C.smooth i)))

/-- The traced second derivative of a one-form on a smooth field. -/
theorem boxOne_apply (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q)) (hX : SmoothField I X)
    (p : M) : C.boxOne η p (X p) = ∑ μ : Fin 4, sign μ *
      (C.covReal (C.alongOne η (C.e μ)) (C.e μ) X p -
        C.covReal η (fun q => C.metric.vectorDerivative (C.e μ) q (C.e μ q)) X p) := by
  have hF := External.regular_one C.metric.toSmoothMetric C.e sign C.smooth C.decompose B η hη
  refine Finset.sum_congr rfl fun μ _ => congrArg (sign μ * ·) ?_
  have h := External.second C.atlas C.metric.toSmoothMetric hF (C.e μ) (Y := C.e μ) (C.smooth μ) p
  have ho : External.one I (C.alongOne η (C.e μ)) =
      Cap.along C.atlas g B (C.e μ) (External.one I η) :=
    funext fun q => (oneFormEquiv _).symm_apply_apply _
  rw [h, map_sub, LinearMap.sub_apply, ← ho]
  exact congrArg₂ (· - ·)
    (C.alongOne_apply (C.smooth_alongOne hη (C.smooth μ)) (C.e μ) hX p)
    (C.alongOne_apply hη _ hX p)

/-- The wave operator on the pairing of a real one-form with a field. -/
theorem box_pairing (hη : ∀ i, SmoothScalar I fun q => η q (C.e i q)) (hX : SmoothField I X)
    (p : M) : C.box (fun q => η q (X q)) p = C.boxOne η p (X p) +
      2 * ∑ μ : Fin 4, sign μ *
        C.covReal η (C.e μ) (fun q => C.metric.vectorDerivative X q (C.e μ q)) p +
      η p (C.boxField X p) := by
  rw [C.box_apply (C.smooth_pairing hη hX), C.boxOne_apply hη hX, boxField, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hD : SmoothField I fun q => C.metric.vectorDerivative X q (C.e μ q) :=
    C.metric.smooth_vectorDerivative C.atlas (C.smooth μ) hX
  have he : D I (C.e μ) (fun q => η q (X q)) = fun q => C.alongOne η (C.e μ) q (X q) +
      η q (C.metric.vectorDerivative X q (C.e μ q)) := funext fun q => by
    rw [C.alongOne_apply hη _ hX, covReal, sub_add_cancel]
  have hd : D I (C.e μ) (fun q => C.alongOne η (C.e μ) q (X q) +
      η q (C.metric.vectorDerivative X q (C.e μ q))) p =
      D I (C.e μ) (fun q => C.alongOne η (C.e μ) q (X q)) p +
        D I (C.e μ) (fun q => η q (C.metric.vectorDerivative X q (C.e μ q))) p :=
    action_add (C.smooth_pairing (C.smooth_alongOne hη (C.smooth μ)) hX)
      (C.smooth_pairing hη hD) p
  have ha := C.alongOne_apply hη (C.e μ) hD p
  rw [he, hd, map_smul, map_sub, smul_eq_mul]
  simp only [covReal, D] at ha ⊢
  rw [ha]
  ring

end Curvature.Connection.Setting
