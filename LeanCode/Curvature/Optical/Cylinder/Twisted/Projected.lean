import Curvature.Optical.Cylinder.Twisted.Along

/-!
# The projected derivative of the slice form

For `st:first-optical:twisted` write F for the endomorphism dual to k on
the slice bundle and P for its derivative in the cylinder frame. The
alternating part and the trace are curvature rows, up to the lapse
Hessian and the square of k. The curvature of the slice connection is
the projected ambient curvature with two products of normal derivatives.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base} {F Y : A.Section}

local notation "D" => domain s
local notation "ν" => N I g t u
local notation "∇" => A.metric.vectorDerivative

set_option backward.isDefEq.respectTransparency false

/-- The endomorphism with $g(FY,Z)=k(Y,Z)$ on the slice bundle. -/
def sliceForm (z : Base) (Y : TangentSpace I (A.Φ z)) : TangentSpace I (A.Φ z) :=
  -(∇ A.T (A.Φ z) Y)

theorem sliceForm_pair (z : Base) (Y Z : TangentSpace I (A.Φ z)) :
    g (A.Φ z) (A.sliceForm z Y) Z = A.k (A.Φ z) Y Z := by
  rw [sliceForm,map_neg,neg_apply]
  rfl

/-- The product connection on endomorphisms of the slice bundle. -/
def endDerivative (W : ∀ z : Base, TangentSpace I (A.Φ z) → TangentSpace I (A.Φ z))
    (Y : A.Section) (z V : Base) : TangentSpace I (A.Φ z) :=
  A.nablaE (fun y => W y (Y y)) z V - W z (A.nablaE Y z V)

def P (z : Base) (i j : Fin 3) : TangentSpace I (A.Φ z) :=
  A.endDerivative A.sliceForm (A.spatialFrame j) z (A.frame z i)
def curl (z : Base) (i j : Fin 3) : TangentSpace I (A.Φ z) := A.P z i j - A.P z j i
def trace (z : Base) : TangentSpace I (A.Φ z) := ∑ i, A.P z i i

theorem full_neg (hz : z ∈ D) (F : A.Section) (V : Base) :
    A.full (fun y => -F y) z V = -A.full F z V := by
  have he : A.components (A.Φ z) (fun y => -F y) = fun y => -A.components (A.Φ z) F y :=
    funext fun _ => map_neg _ _
  rw [full,full,← map_neg]
  congr 1
  rw [ambient,ambient,he,Along.cov,Along.cov,fderivWithin_fun_neg (A.unique hz),neg_apply,map_neg]
  abel

/-- The projection to the slice as a linear map. -/
theorem project_add (p : M) (Y Z : TangentSpace I p) :
    A.project p (Y+Z) = A.project p Y + A.project p Z := by
  simp only [← A.spatialMap_apply,map_add]
theorem project_neg (p : M) (Y : TangentSpace I p) : A.project p (-Y) = -A.project p Y := by
  simp only [← A.spatialMap_apply,map_neg]
theorem project_sub (p : M) (Y Z : TangentSpace I p) :
    A.project p (Y-Z) = A.project p Y - A.project p Z := by
  simp only [← A.spatialMap_apply,map_sub]
theorem project_smul (p : M) (c : ℝ) (Y : TangentSpace I p) :
    A.project p (c • Y) = c • A.project p Y := by
  simp only [← A.spatialMap_apply,map_smul]
theorem project_fix {p : M} {Y : TangentSpace I p} (h : g p (A.T p) Y = 0) :
    A.project p Y = Y := A.spatialMap_fix p Y h
theorem project_T (p : M) : A.project p (A.T p) = 0 := by
  rw [project,A.T_unit,neg_one_smul,add_neg_cancel]

theorem normal_spatial (p : M) (Y : TangentSpace I p) : g p (A.T p) (∇ A.T p Y) = 0 := by
  have h := A.metric.pair_deriv (X := A.T) (Y := A.T) A.T_smooth A.T_smooth p Y
  have he : (fun q => g q (A.T q) (A.T q)) = fun _ => (-1:ℝ) := funext A.T_unit
  rw [he,mvfderiv_const,zero_apply,A.metric.symm p (∇ A.T p Y)] at h
  exact (by linarith : _ = (0:ℝ))

theorem project_normal (p : M) (Y : TangentSpace I p) :
    ∇ A.T p (A.project p Y) = ∇ A.T p Y + g p Y (A.T p) • ∇ A.T p (A.T p) := by
  rw [project,map_add,map_smul]

variable (C : Connection.Setting I g t)

variable {A}

/-- The projected derivative of F in terms of the second derivative of T. -/
theorem Regular.endDerivative_eq (hY : A.Regular Y) (hs : A.IsSpatial Y) (hz : z ∈ D) (V : Base) :
    A.endDerivative A.sliceForm Y z V =
      -A.project (A.Φ z) (C.normalSecond (A.Φ z) (A.push z V) (Y z)) -
        g (A.Φ z) (Y z) (∇ A.T (A.Φ z) (A.push z V)) • C.acceleration (A.Φ z) := by
  have hp := A.pairing hz (hY.diff hz) (A.restrict_diff A.T_smooth hz) V
  have he : ∀ y ∈ D, g (A.Φ y) (Y y) (A.restrict A.T y) = (fun _ => (0:ℝ)) y := fun y hy =>
    (A.metric.symm _ _ _).trans (hs y hy)
  rw [fderivWithin_congr he (he z hz),fderivWithin_const_apply,zero_apply,
    A.full_restrict A.T_smooth hz] at hp
  have hW : g (A.Φ z) (A.full Y z V) (A.T (A.Φ z)) =
      -g (A.Φ z) (Y z) (∇ A.T (A.Φ z) (A.push z V)) := eq_neg_of_add_eq_zero_left hp.symm
  have hf := A.full_neg hz (fun y => ∇ A.T (A.Φ y) (Y y)) V
  rw [endDerivative,A.nablaE_full hz,A.nablaE_full hz]
  change A.project (A.Φ z) (A.full (fun y => -(∇ A.T (A.Φ y) (Y y))) z V) -
    -(∇ A.T (A.Φ z) (A.project (A.Φ z) (A.full Y z V))) = _
  rw [hf,hY.full_normal C hz,A.project_neg,A.project_add,A.project_normal,
    A.project_fix (A.normal_spatial (A.Φ z) (A.full Y z V)),hW]
  change _ - -(_ + _ • C.acceleration (A.Φ z)) = _
  rw [neg_smul]
  abel

/-- Curvature of the slice connection on a spatial section. -/
theorem Regular.curvatureE_eq (hY : A.Regular Y) (hs : A.IsSpatial Y) (hz : z ∈ D) (V W : Base) :
    A.curvatureE Y z V W = A.project (A.Φ z)
        (A.metric.mixed (A.Φ z) (A.push z V) (A.push z W) (Y z)) +
      g (A.Φ z) (Y z) (∇ A.T (A.Φ z) (A.push z V)) • ∇ A.T (A.Φ z) (A.push z W) -
      g (A.Φ z) (Y z) (∇ A.T (A.Φ z) (A.push z W)) • ∇ A.T (A.Φ z) (A.push z V) := by
  have hp (y) (hy : y ∈ D) (V : Base) : g (A.Φ y) (A.full Y y V) (A.T (A.Φ y)) =
      -g (A.Φ y) (Y y) (∇ A.T (A.Φ y) (A.push y V)) := by
    have hp := A.pairing hy (hY.diff hy) (A.restrict_diff A.T_smooth hy) V
    have he : ∀ y ∈ D, g (A.Φ y) (Y y) (A.restrict A.T y) = (fun _ => (0:ℝ)) y := fun y hy =>
      (A.metric.symm _ _ _).trans (hs y hy)
    rw [fderivWithin_congr he (he y hy),fderivWithin_const_apply,zero_apply,
      A.full_restrict A.T_smooth hy] at hp
    exact eq_neg_of_add_eq_zero_left hp.symm
  have h (V W : Base) : A.nablaE (fun y => A.nablaE Y y W) z V =
      A.project (A.Φ z) (A.full (fun y => A.full Y y W) z V) -
        g (A.Φ z) (Y z) (∇ A.T (A.Φ z) (A.push z W)) • ∇ A.T (A.Φ z) (A.push z V) := by
    have hf := hY.full (V := fun _ => W) contDiffOn_const
    have hc := hf.pair (A.regular_restrict A.T_smooth)
    have he : ∀ᶠ y in 𝓝[D] z, A.nablaE Y y W =
        A.full Y y W + g (A.Φ y) (A.full Y y W) (A.restrict A.T y) • A.restrict A.T y := by
      filter_upwards [self_mem_nhdsWithin] with y hy using A.nablaE_full hy Y W
    have hcd := (hc z hz).differentiableWithinAt (by simp)
    have hT := A.restrict_diff A.T_smooth hz
    rw [A.nablaE_full hz,A.full_congr hz he,A.full_add hz (hf.diff hz)
      (((A.regular_restrict A.T_smooth).smul hc).diff hz),A.full_smul hz hT hcd,
      A.full_restrict A.T_smooth hz,A.project_add,A.project_add,A.project_smul,A.project_smul,
      show A.restrict A.T z = A.T (A.Φ z) from rfl,hp z hz,A.project_T,smul_zero,zero_add,
      A.project_fix (A.normal_spatial (A.Φ z) _),neg_smul,← sub_eq_add_neg]
  rw [curvatureE,h,h,← hY.full_comm hz V W,A.project_sub]
  abel

end Curvature.Optical.Cylinder.Data
