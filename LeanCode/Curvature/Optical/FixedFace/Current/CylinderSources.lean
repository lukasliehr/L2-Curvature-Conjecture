import Curvature.Measure.ProductDivergence.Normal
import Curvature.Optical.Cylinder.Transfer
import Curvature.Optical.FixedFace.Current.CylinderFrame

/-!
# The source arrays of the current on the cylinder

For `st:fd109-1:cylinder-energy`. In the adapted frame the alternating part and the trace of the
derivative of k are the projected curl and trace of `st:first-optical:twisted`, the curvature array
is the curvature of the slice connection, and the difference of the two connections is `Q = ∇I`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open FixedFace
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

/-! ## The derivative of the second form -/

/-- The derivative of the dual endomorphism is the derivative of the form. -/
theorem P_entry (C : Connection.Setting I g t) (hz : z ∈ D) (i j a : Fin 3) :
    g (A.Φ z) (A.P z i j) (A.spatialFrame a z) =
      firstArray D A.field A.coefficient (A.formEntry A.kForm) i j a z := by
  have hk : A.SmoothForm A.kForm := A.kForm_smooth C
  have hs (i) := A.spatialFrame_spatial i
  have hl (y : Base) (Y : TangentSpace I (A.Φ y)) :
      g (A.Φ y) (A.T (A.Φ y)) (A.sliceForm y Y) = 0 := by
    rw [sliceForm,map_neg,A.normal_spatial,neg_zero]
  have hr : A.Regular fun y => A.sliceForm y (A.spatialFrame j y) := by
    refine (hk.regular_transfer (A.frame_smooth j)).congr fun y hy => ?_
    refine (A.spatial_sum hy (hl y _)).trans ((Finset.sum_congr rfl fun a _ => ?_).trans
      (A.transfer_apply _ _ _).symm)
    exact congrArg (· • A.spatialFrame a y) (A.sliceForm_pair y _ _)
  have hr' : A.IsSpatial fun y => A.sliceForm y (A.spatialFrame j y) := fun y _ => hl y _
  have hm := A.metricity hz hr' (hs a) (hr.diff hz) ((A.regular_spatialFrame a).diff hz)
    (A.frame z i)
  have he : (fun y => g (A.Φ y) (A.sliceForm y (A.spatialFrame j y)) (A.spatialFrame a y)) =
      A.formEntry A.kForm j a := funext fun y => A.sliceForm_pair y _ _
  rw [he,A.sliceForm_pair] at hm
  rw [hk.first_array hz,← hk.slot (A.regular_spatialFrame j) (hs j) (A.regular_spatialFrame a)
    (hs a) hz,slotDerivative]
  change _ = fderivWithin ℝ (A.formEntry A.kForm j a) D z (A.frame z i) - _ - _
  rw [hm,P,endDerivative,map_sub,sub_apply,A.sliceForm_pair,kForm_apply,kForm_apply]
  ring

theorem curl_array (C : Connection.Setting I g t) (hz : z ∈ D) :
    curlSq (firstArray D A.field A.coefficient (A.formEntry A.kForm)) z = A.curlSize z ^ 2 := by
  have hp (i j) : 0 ≤ A.lengthSq z (A.curl z i j) := by
    rw [A.square_sum hz (A.curl_spatial z i j)]
    positivity
  rw [curlSize,Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp i j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [A.square_sum hz (A.curl_spatial z i j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [curl,map_sub,sub_apply,A.P_entry C hz,A.P_entry C hz]

theorem trace_array (C : Connection.Setting I g t) (hz : z ∈ D) :
    traceSq (firstArray D A.field A.coefficient (A.formEntry A.kForm)) z = A.traceSize z ^ 2 := by
  have hp : 0 ≤ A.lengthSq z (A.trace z) := by
    rw [A.square_sum hz (A.trace_spatial z)]
    positivity
  rw [traceSize,Real.sq_sqrt hp,A.square_sum hz (A.trace_spatial z)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trace,map_sum,sum_apply]
  simp only [A.P_entry C hz]

/-! ## The curvature of the slice connection -/

theorem omega_linear (hz : z ∈ D) (c : ℝ) (V V' : Base) (k l : Fin 3) :
    A.omega z (c • V + V') k l = c * A.omega z V k l + A.omega z V' k l := by
  rw [omega,A.nablaE_linear hz,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rfl

theorem omega_zero (hz : z ∈ D) (k l : Fin 3) : A.omega z 0 k l = 0 := by
  have h := A.omega_linear hz 1 0 0 k l
  rw [smul_zero,add_zero,one_mul] at h
  linarith

/-- The connection form of two frame vectors as a linear form. -/
def omegaForm (k l : Fin 3) (y : Base) : Base →L[ℝ] ℝ :=
  ∑ a, A.omega y (ProductDivergence.full 2 a) k l •
    ((ProductDivergence.full 2).coord a).toContinuousLinearMap

theorem omegaForm_apply (hz : z ∈ D) (k l : Fin 3) (V : Base) :
    A.omegaForm k l z V = A.omega z V k l := by
  have h₀ := A.omega_zero hz k l
  let L : Base →ₗ[ℝ] ℝ :=
    { toFun := fun V => A.omega z V k l
      map_add' := fun V V' => by simpa using A.omega_linear hz 1 V V' k l
      map_smul' := fun c V => by simpa [h₀] using A.omega_linear hz c V 0 k l }
  have h := congrArg L ((ProductDivergence.full 2).sum_repr V)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  refine Eq.trans ?_ h
  simp only [omegaForm,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem omegaForm_smooth (k l : Fin 3) : ContDiffOn ℝ ∞ (A.omegaForm k l) D :=
  ContDiffOn.sum fun a _ => (A.omega_smooth (V := fun _ => ProductDivergence.full 2 a)
    contDiffOn_const k l).smul contDiffOn_const

/-- The derivative of a coefficient along a moving vector field. -/
theorem omega_moving (hz : z ∈ D) {Y : Base → Base} (hY : DifferentiableWithinAt ℝ Y D z)
    (V : Base) (k l : Fin 3) : fderivWithin ℝ (fun y => A.omega y (Y y) k l) D z V =
      fderivWithin ℝ (fun y => A.omega y (Y z) k l) D z V +
        A.omega z (fderivWithin ℝ Y D z V) k l := by
  have hd := ((A.omegaForm_smooth k l z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have he (Y : Base → Base) : ∀ y ∈ D, A.omega y (Y y) k l = A.omegaForm k l y (Y y) :=
    fun y hy => (A.omegaForm_apply hy k l _).symm
  have h₁ := fderivWithin_congr (𝕜 := ℝ) (he Y) (he Y z hz)
  have h₂ := fderivWithin_congr (𝕜 := ℝ) (he fun _ => Y z) (he (fun _ => Y z) z hz)
  rw [h₁,h₂,(hd.clm_apply hY.hasFDerivWithinAt).fderivWithin (A.unique hz),
    (hd.clm_apply (hasFDerivWithinAt_const (Y z) z D)).fderivWithin (A.unique hz)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
    A.omegaForm_apply hz,A.omega_zero hz]
  ring

/-- The derivative of a coefficient in a constant direction. -/
theorem omega_constant (hz : z ∈ D) (V W : Base) (k l : Fin 3) :
    fderivWithin ℝ (fun y => A.omega y W k l) D z V =
      g (A.Φ z) (A.nablaE (fun y => A.nablaE (A.spatialFrame k) y W) z V) (A.spatialFrame l z) +
        ∑ m, A.omega z W k m * A.omega z V l m := by
  have hr : A.Regular fun y => A.nablaE (A.spatialFrame k) y W :=
    (A.regular_spatialFrame k).nablaE (V := fun _ => W) contDiffOn_const
  refine (A.metricity hz (fun y _ => A.nablaE_spatial _ _ _) (A.spatialFrame_spatial l)
    (hr.diff hz) ((A.regular_spatialFrame l).diff hz) V).trans (congrArg _ ?_)
  rw [A.nabla_expand hz W k]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => congrArg _ (A.metric.symm _ _ _)

/-- The curvature array is the curvature of the slice connection. -/
theorem curvature_array (hz : z ∈ D) (i j l k : Fin 3) :
    curvatureArray A.h D A.field A.coefficient i j l k z =
      g (A.Φ z) (A.bundleCurvature z i j k) (A.spatialFrame l z) := by
  have hF := A.faceFrame
  have hd (i j : Fin 3) : FixedFace.along D A.field (A.coefficient j l k) i z =
      g (A.Φ z) (A.nablaE (fun y => A.nablaE (A.spatialFrame k) y (A.frame z j)) z (A.frame z i))
        (A.spatialFrame l z) + ∑ m, A.coefficient j m k z * A.coefficient i m l z +
          A.omega z (fderivWithin ℝ (A.field j) D z (A.field i z)) k l := by
    refine (A.omega_moving hz (hF.frame_diff j hz) (A.field i z) k l).trans ?_
    exact congrArg (· + _) (A.omega_constant hz (A.field i z) (A.field j z) k l)
  have hb : A.omega z (fderivWithin ℝ (A.field j) D z (A.field i z)) k l -
      A.omega z (fderivWithin ℝ (A.field i) D z (A.field j z)) k l =
        ∑ m, (conn A.h D A.field i m j z - conn A.h D A.field j m i z) *
          A.coefficient m l k z := by
    have h := congrArg (A.omegaForm k l z) (hF.bracket hz i j)
    rw [map_sub,map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    simp only [A.omegaForm_apply hz] at h
    exact h
  have hs (i m : Fin 3) : A.coefficient i m l z = -A.coefficient i l m z :=
    A.coefficient_skew hz i m l
  rw [curvatureArray,hd,hd,← hb,bundleCurvature,curvatureE,map_sub,sub_apply]
  simp only [hs,mul_neg,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
  simp only [mul_comm (A.coefficient _ l _ z)]
  ring

theorem curvature_size (hz : z ∈ D) :
    curvatureSq (curvatureArray A.h D A.field A.coefficient) z = A.curvatureSize z ^ 2 := by
  have hp (i j k) : 0 ≤ A.lengthSq z (A.bundleCurvature z i j k) := by
    rw [A.square_sum hz (A.bundleCurvature_spatial z i j k)]
    positivity
  rw [curvatureSize,Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hp i j k)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [A.square_sum hz (A.bundleCurvature_spatial z i j k)]
  exact Finset.sum_congr rfl fun l _ => by rw [A.curvature_array hz]

/-! ## The difference of the connections -/

theorem difference_array (hz : z ∈ D) (i l j : Fin 3) :
    A.coefficient i l j z - conn A.h D A.field i l j z =
      g (A.Φ z) (A.Q z (A.frame z i) (A.frame z j)) (A.spatialFrame l z) := by
  have h : A.Q z (A.frame z i) (A.frame z j) = A.nablaE (A.spatialFrame j) z (A.frame z i) -
      A.identify z (A.nabla (A.field j) z (A.frame z i)) :=
    A.D_eval hz A.identifyL_spatial (A.identify_components_diff hz)
      (A.faceFrame.frame_diff j hz) (A.frame z i)
  rw [h,map_sub,sub_apply]
  refine congrArg₂ (· - ·) rfl ?_
  exact (A.identify_isometry hz _ _).symm

theorem difference_size (hz : z ∈ D) :
    √(∑ i, ∑ j, ∑ l, (A.coefficient i l j z - conn A.h D A.field i l j z) ^ 2) ≤
      √2 * ‖A.kEntries z‖ := by
  refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) (A.Q_bound hz)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : g (A.Φ z) (A.T (A.Φ z)) (A.Q z (A.frame z i) (A.frame z j)) = 0 := by
    rw [Q,map_sub,A.nablaE_spatial,A.identify_spatial hz,sub_zero]
  exact (Finset.sum_congr rfl fun l _ => by rw [A.difference_array hz]).trans
    (A.square_sum hz hs).symm

theorem array_size (z : Base) : arraySq (A.formEntry A.kForm) z = ‖A.kEntries z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

end Curvature.Optical.Cylinder.Data
