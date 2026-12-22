import Curvature.Optical.Massive.Hessian.Frame

/-!
# Antisymmetric part of the block Hessian

The two derivatives of the row carry different covector connection
corrections. Their difference cancels the frame bracket in the
principal part and completes the rotation curl in the remaining term.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (P : Plane) (D : Block W) {F : X → W} (hF : ContDiff ℝ ∞ F)

include hF

theorem row_derivative (x : X) (i j : Fin 2) :
    fderiv ℝ (fun y => D.grad P F y j) x (P.e x i) =
      fderiv ℝ F x (fderiv ℝ (fun y => P.e y j) x (P.e x i)) +
      fderiv ℝ (fderiv ℝ F) x (P.e x i) (P.e x j) +
      (spin P x j • D.S (fderiv ℝ F x (P.e x i)) +
        fderiv ℝ (fun y => spin P y j) x (P.e x i) • D.S (F x)) := by
  let L := D.S.restrictScalars ℝ
  have hd := hF.differentiable (by simp) x
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he := (P.regular j).differentiable (by simp) x
  have hs := (spin_smooth P j).differentiable (by simp) x
  have hl := L.differentiableAt.comp x hd
  change fderiv ℝ (fun y => fderiv ℝ F y (P.e y j) +
    ((fun z => spin P z j) • (L ∘ F)) y) x (P.e x i) = _
  rw [fderiv_fun_add (hdf.clm_apply he) (hs.smul hl), fderiv_clm_apply hdf he,
    fderiv_smul hs hl, fderiv_comp _ L.differentiableAt hd, L.fderiv]
  rfl

omit hF [IsScalarTower ℝ ℂ W] [InnerProductSpace ℂ W] in
theorem principal (x : X) :
    (fderiv ℝ F x (fderiv ℝ (fun y => P.e y 1) x (P.e x 0)) -
      fderiv ℝ F x (fderiv ℝ (fun y => P.e y 0) x (P.e x 1))) =
      -(spin P x 0 • fderiv ℝ F x (P.e x 0)) -
        spin P x 1 • fderiv ℝ F x (P.e x 1) := by
  rw [← map_sub, bracket_coordinates P, map_sub, map_smul, map_smul, neg_smul]

omit hF [IsScalarTower ℝ ℂ W] in
theorem curvature (x : X) :
    (fderiv ℝ (fun y => spin P y 1) x (P.e x 0) • D.S (F x) -
       fderiv ℝ (fun y => spin P y 0) x (P.e x 1) • D.S (F x)) +
     (spin P x 0 • spin P x 0 • D.S (F x) +
       spin P x 1 • spin P x 1 • D.S (F x)) = -P.gauss x • D.S (F x) := by
  rw [← curl, add_smul, sub_smul, add_smul, sq, sq, mul_smul, mul_smul]

set_option maxHeartbeats 450000 in
theorem antisymmetric [FiniteDimensional ℂ W] (x : X) :
    D.extra.grad P (D.grad P F) x 0 1 - D.extra.grad P (D.grad P F) x 1 0 =
      -P.gauss x • D.S (F x) := by
  have hd := (D.grad_smooth P hF).differentiable (by simp) x
  have hh := hF.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (P.e x 0) (P.e x 1)
  have he := principal P (F := F) x
  have hc := curvature P D (F := F) x
  rw [D.extra_grad P hd 0 1,D.extra_grad P hd 1 0]
  have hw (i j k : Fin 2) : P.coordinates.omega x (P.e x i) j k =
      spin P x i * turn j k := omega_eq P x _ j k
  rw [D.grad_apply P (fun y => D.grad P F y 1),
    D.grad_apply P (fun y => D.grad P F y 0), show P.coordinates.e = P.e from rfl, row_derivative P D hF, row_derivative P D hF]
  simp [Fin.sum_univ_two, hw, turn]
  simp only [Block.grad_apply, map_add, D.S.map_smul_of_tower, show P.coordinates.e = P.e from rfl, hh]
  simp only [smul_add]
  rw [neg_smul] at hc
  rw [smul_comm (spin P x 0) (spin P x 1), ← hc]
  rw [sub_eq_iff_eq_add.mp he]
  abel

end Curvature.Optical.Massive.Hessian
