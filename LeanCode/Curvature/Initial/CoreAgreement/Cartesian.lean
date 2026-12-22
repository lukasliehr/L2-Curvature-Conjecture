import Curvature.Initial.CoreAgreement.Inputs

/-!
# Cartesian derivative majorants for the first angular variations

For a fixed normalized Cartesian axis, subtract the connection from
the vector derivative and add its action on each covariant tensor
slot. The lapse derivative splits orthogonally into its tangential
part and the derivative along the normal.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open scoped ENNReal
open ForcedStrip
open ForcedStrip.Norms (stripLp stripSup magnitude leafLp mixedH leafH)
open SelectedCartesian (inner FirstBounds)
open Continuity (dV length)

variable {C B K : ℝ} {q : ℝ≥0∞}


open ForcedStrip.VectorTrace (covTwo covTwo_axis covTwo_tensorD)
open ForcedStrip.VectorTrace.Elliptic (norm_le_length length_le_norm form_le covTwo_le)
open ForcedStrip.FirstNormal.Half (twoSlots)
open Low (symbolLength vectorSize)
open Sobolev (norm_axis)

private theorem neighborhood (hx : x ∈ F.inside w) : F.S w ∈ 𝓝 x :=
  mem_of_superset ((F.open_inside w).mem_nhds hx) fun _ hy => hy.1

theorem projection_deriv {ι : Type} [Fintype ι] {V : Ambient → EuclideanSpace ℝ ι}
    (hv : Regular (F.S w) V) (hx : x ∈ F.inside w) (i : ι) (j : Fin 3) :
    fderiv ℝ (fun y => V y i) x (axis j) = fderivWithin ℝ V (F.S w) x (axis j) i := by
  have hd := (hv.smooth.contDiffAt (neighborhood hx)).differentiableAt (by simp)
  rw [fderivWithin_of_mem_nhds (neighborhood hx)]
  exact DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    hd.hasFDerivAt).fderiv) (axis j)

variable (H : Datum τ CL ε g k F) (hs : ε ≤ First.threshold CL)
    (hi : core ⊆ F.S w) (d : Direction w)
local notation "V" => F.v w g d
local notation "W'" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "A₁" => First.constant CL

include H

private theorem axis_length (x : Ambient) (i : Fin 3) : length (g x) (axis i) ≤ 2 :=
  (length_le_norm H.ambient x _).trans_eq (by rw [norm_axis,mul_one])

theorem lapse_entry (hx : x ∈ F.inside w) (i : Fin 3) :
    ‖fderiv ℝ V x (axis i)‖ ≤ 2 * (vectorSize g (F.dP g w V) x + |F.r w g d x|) := by
  let G := F.gradScalar g w V x
  have hp := H.ambient.data.positive x
  have hv : length (g x) G ≤ vectorSize g (F.dP g w V) x + |F.r w g d x| := by
    have hh := LapseMultipliers.projection_sq H hx.1 G
    rw [RicciCoordinates.form_symm (H.ambient.data.metric_symm x) G (F.N g w x)] at hh
    change vectorSize g (F.dP g w V) x ^ 2 + F.r w g d x ^ 2 = length (g x) G ^ 2 at hh
    have hn : 0 ≤ vectorSize g (F.dP g w V) x := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (add_nonneg hn (abs_nonneg _))
    rw [← hh,add_sq,sq_abs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  rw [Real.norm_eq_abs,← fderivWithin_of_mem_nhds (neighborhood hx),← F.scalar_musical
    H.ambient.data.positive]
  exact (form_le hp _ _).trans ((mul_le_mul hv (axis_length H x _)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hv)).trans_eq (mul_comm ..))

include hs in
theorem vector_entry (hx : x ∈ F.inside w) (i j : Fin 3) :
    ‖fderiv ℝ (fun y => (W' y - d.e) i) x (axis j)‖ ≤
      4 * F.vectorDLength g w W' x + (27 * (A₁ + 1)) * symbolLength g x := by
  change ‖fderiv ℝ (fun y => W' y i - d.e i) x (axis j)‖ ≤ _
  rw [fderiv_sub_const,projection_deriv (H.inverse.regular_W H.ambient d) hx]
  let b := Chart.christoffel (field g) x (axis j) (W' x)
  have he : fderivWithin ℝ W' (F.S w) x (axis j) = F.vectorD g w W' x (axis j) - b :=
    (add_sub_cancel_right _ b).symm
  rw [he]
  refine (PiLp.norm_apply_le _ _).trans ((norm_sub_le _ b).trans (add_le_add ?_ ?_))
  · have hh := FirstNormal.vector_direction_le H w W' x (axis j)
    have h₀ : 0 ≤ F.vectorDLength g w W' x := Real.sqrt_nonneg _
    exact (norm_le_length H.ambient x _).trans
      ((mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_left (axis_length H x j) h₀)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring))
  · refine (VectorTrace.Errors.gamma_le H x (axis j) (W' x)).trans ?_
    rw [norm_axis,mul_one]
    exact (mul_le_mul_of_nonneg_left (W_size H hs d hx.1)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (norm_nonneg _))).trans_eq (by unfold symbolLength; ring)

theorem tensor_value (x : Ambient) (i j : Fin 3) :
    ‖T x (twoSlots (i,j))‖ ≤ 4 * magnitude g T x := by
  change ‖T x (Fin.elim0,![i,j])‖ ≤ _
  rw [Real.norm_eq_abs,← covTwo_axis]
  have hh := covTwo_le (H.ambient.data.positive x) (T x) (axis i) (axis j)
  exact hh.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (axis_length H x i) (Norms.length_nonneg _ _))
    (axis_length H x j) (Real.sqrt_nonneg _) (mul_nonneg (Norms.length_nonneg _ _) (by norm_num))).trans_eq (by unfold magnitude; ring))

private theorem gamma_length (x : Ambient) (i j : Fin 3) :
    length (g x) (Chart.christoffel (field g) x (axis i) (axis j)) ≤ 54 * symbolLength g x := by
  have hh := VectorTrace.Errors.gamma_le H x (axis i) (axis j)
  rw [norm_axis,norm_axis,mul_one,mul_one] at hh
  exact (length_le_norm H.ambient x _).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem tensor_entry (hx : x ∈ F.inside w) (a i j : Fin 3) :
    ‖fderiv ℝ (fun y => T y (twoSlots (i,j))) x (axis a)‖ ≤
      8 * F.tensorDLength g w T x + 216 * (symbolLength g x * magnitude g T x) := by
  rw [projection_deriv (H.inverse.regular_T₁ H.ambient d) hx,Real.norm_eq_abs]
  let G := Chart.christoffel (field g) x (axis a)
  let A := F.tensorD g w T x (axis a)
  have he : fderivWithin ℝ T (F.S w) x (axis a) (twoSlots (i,j)) =
      covTwo A (axis i) (axis j) + covTwo (T x) (G (axis i)) (axis j) +
      covTwo (T x) (axis i) (G (axis j)) := by
    unfold A G
    rw [covTwo_tensorD,covTwo_axis,add_right_comm,sub_add_cancel,sub_add_cancel]
    rfl
  rw [he]
  have hp := H.ambient.data.positive x
  have h₀ : 0 ≤ F.tensorDLength g w T x := Real.sqrt_nonneg _
  have ht := Norms.length_nonneg (g x) (T x)
  have ha := (FirstNormal.tensor_direction_le H w T x (axis a)).trans
    (mul_le_mul_of_nonneg_left (axis_length H x a) h₀)
  have h₁ := (covTwo_le hp A (axis i) (axis j)).trans
    (mul_le_mul (mul_le_mul ha (axis_length H x i) (Real.sqrt_nonneg _) (by positivity))
      (axis_length H x j) (Real.sqrt_nonneg _) (by positivity))
  have hΓ := gamma_length H x a
  have hG : 0 ≤ symbolLength g x := norm_nonneg _
  have h₂ := (covTwo_le hp (T x) (G (axis i)) (axis j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hΓ i) ht)
      (axis_length H x j) (Real.sqrt_nonneg _) (by positivity))
  have h₃ := (covTwo_le hp (T x) (axis i) (G (axis j))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (axis_length H x i) ht)
      (hΓ j) (Real.sqrt_nonneg _) (by positivity))
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  unfold magnitude
  ring

end Curvature.Initial.CoreAgreement
