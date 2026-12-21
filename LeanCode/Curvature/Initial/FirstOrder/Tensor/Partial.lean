import Curvature.Initial.FirstOrder.Tensor.Basic
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Cartesian derivative of a mixed tensor

For `st:fd067-1:graph-first-order`, each upper and lower index
contributes one connection correction, including the case of no
indices. All estimates use only the ambient ellipticity bounds and
the Hilbert comparison for tensors of the specified type.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Ambient Label form_bound op_inverse)
open RicciCoordinates (Mat form field grad)
open Sobolev (axis)
open Continuity (region)
open SpatialBounds (partialLength)

variable {m r s : ℕ} {g : Field} {b : ℝ} {f dt : Label → ℝ}
    (h : GraphMeasures.Data b g f dt)

private theorem sum_bound {n : ℕ} {u : Fin n → ℝ} {A : ℝ} (hu : ∀ i, |u i| ≤ A) :
    |∑ i, u i| ≤ (n:ℝ) * A := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hu i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem matrix_entry (A : Mat 3) (i j : Fin 3) : |A i j| ≤ ‖euclideanOperator A‖ := by
  have he : A i j = form A (axis i) (axis j) := (RicciCoordinates.form_axis A i j).symm
  rw [he]
  simpa only [Sobolev.norm_axis,mul_one] using form_bound A (axis i) (axis j)

private theorem grad_entry (g : Field) (x : Ambient) (i j k : Fin 3) :
    |grad g x i j k| ≤ partialLength g x := by
  refine ((matrix_entry _ _ _).trans (opNorm_le_frobenius _)).trans (Real.le_sqrt_of_sq_le ?_)
  exact Finset.single_le_sum (f := fun a => ‖grad g x a‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem lower_entry (g : Field) (x : Ambient) (i j k : Fin 3) :
    |RicciCoordinates.L (grad g x) i j k| ≤ 3 * partialLength g x := by
  unfold RicciCoordinates.L
  exact (abs_sub ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (grad_entry g x i j k) (grad_entry g x j i k)))
    (grad_entry g x k i j)).trans_eq (by ring))

include h in
private theorem gamma_axis (x : Ambient) (k i j : Fin 3) :
    |Chart.christoffel (field g) x (axis i) (axis j) k| ≤ 9 * partialLength g x := by
  have hg : RicciCoordinates.Metric₂ g univ :=
    ⟨isOpen_univ,h.metric.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      fun y _ => Matrix.isHermitian_iff_isSymm.mp (h.definite y).isHermitian,
      fun y _ => (h.definite y).det_pos.ne'⟩
  have hi : ‖euclideanOperator (g x)⁻¹‖ ≤ 2 :=
    (op_inverse (h.definite x) (by norm_num : (0:ℝ) < 1/2)
      (fun v => (h.bounds x v).1)).trans_eq (by norm_num)
  change |Chart.christoffel (field g) x (RicciCoordinates.axis i) (RicciCoordinates.axis j) k| ≤ _
  rw [← RicciCoordinates.Γ_chart hg h.metric.contDiffOn (mem_univ x),
    RicciCoordinates.Γ,RicciCoordinates.G,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he (l : Fin 3) :
      |(g x)⁻¹ k l * RicciCoordinates.L (grad g x) i j l| ≤ 2 * (3 * partialLength g x) := by
    rw [abs_mul]
    exact mul_le_mul ((matrix_entry _ _ _).trans hi) (lower_entry _ _ _ _ _) (abs_nonneg _)
      (by norm_num)
  exact (mul_le_mul_of_nonneg_left (sum_bound he) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (by push_cast; ring)

include h in
theorem gamma_bound (x v : Ambient) (k j : Fin 3) :
    |gamma g x v k j| ≤ 27 * ‖v‖ * partialLength g x := by
  let L : Ambient →L[ℝ] ℝ := (EuclideanSpace.proj k).comp
    ((Chart.christoffel (field g) x).flip (axis j))
  change |L v| ≤ _
  have he : L v = ∑ i, v i * L (axis i) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [he]
  have hb (i : Fin 3) : |v i * L (axis i)| ≤ ‖v‖ * (9 * partialLength g x) := by
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (gamma_axis h x k i j)
      (abs_nonneg _) (norm_nonneg _)
  exact (sum_bound hb).trans_eq (by push_cast; ring)

def partialK (r s : ℕ) (C : ℝ) := 2*C + 81*((r:ℝ)+s)*C

theorem partialK_one (r s : ℕ) {C : ℝ} (hC : 1 ≤ C) : 1 ≤ partialK r s C :=
  (show 1 ≤ 2*C by linarith).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (zero_le_one.trans hC)))

private theorem component_bound {Γ : Mat 3} {U D : Curvature.Tensor.Entries (Fin 3) r s}
    {L M N : ℝ} (hΓ : ∀ i j, |Γ i j| ≤ L) (hU : ∀ I J, |U I J| ≤ M)
    (I : Word r) (J : Word s) (hD : |Curvature.Tensor.covar Γ U D I J| ≤ N) :
    |D I J| ≤ N + ((r:ℝ)+s) * 3 * (L*M) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hΓ 0 0)
  have he (i j : Fin 3) (a : Word r) (b : Word s) : |Γ i j * U a b| ≤ L*M := by
    rw [abs_mul]
    exact mul_le_mul (hΓ i j) (hU a b) (abs_nonneg _) hL
  have h₁ := sum_bound (fun i : Fin r => sum_bound (fun j : Fin 3 =>
    he (I i) j (Function.update I i j) J))
  have h₂ := sum_bound (fun i : Fin s => sum_bound (fun j : Fin 3 =>
    he j (J i) I (Function.update J i j)))
  rw [Curvature.Tensor.covar_apply] at hD
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hD).1,(abs_le.mp hD).2,(abs_le.mp h₁).1,
    (abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

set_option maxHeartbeats 500000 in
include h in
theorem partialBound (T : TField m r s) {C : ℝ} (hC : 1 ≤ C)
    (hupper : ∀ (x : Ambient) (W : Array m r s) (i : Slot m r s),
      |component W i| ≤ C * length (g x) W)
    (hd : ∀ x v, length (g x) (cov b g f T x v) ≤ 2 * ‖v‖ * derivSize b g f T x)
    (i : Slot m r s) {x : Ambient} (hx : x ∈ interior (region b f)) :
    ‖fderiv ℝ (entry T i) x‖ ≤ partialK r s C *
      (derivSize b g f T x + partialLength g x * size g T x) := by
  have h₀ := zero_le_one.trans hC
  have hq : 0 ≤ derivSize b g f T x := Real.sqrt_nonneg _
  have hp : 0 ≤ partialLength g x := Real.sqrt_nonneg _
  have hu : 0 ≤ size g T x := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (zero_le_one.trans (partialK_one r s hC)) (by positivity)) fun v => ?_
  have hcov := (hupper x (cov b g f T x v) i).trans
    (mul_le_mul_of_nonneg_left (hd x v) h₀)
  have heb : ∀ I J, |T i.1 x I J| ≤ C * size g T x :=
    fun I J => hupper x (values T x) (i.1,I,J)
  have him := component_bound (D := ordinary b f T x v i.1)
    (gamma_bound h x v) heb i.2.1 i.2.2 hcov
  change |fderivWithin ℝ (entry T i) (region b f) x v| ≤ _ at him
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] at him
  rw [Real.norm_eq_abs]
  refine him.trans ?_
  unfold partialK
  linarith only [show 0 ≤ 2*C * (partialLength g x * size g T x) * ‖v‖ by positivity,
    show 0 ≤ 81*((r:ℝ)+s)*C * derivSize b g f T x * ‖v‖ by positivity]

end Curvature.Initial.FirstOrder.Tensor
