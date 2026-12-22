import Curvature.Initial.SelectedCartesian

/-!
# Covariant derivatives on the exterior

Estimate the first and second covariant derivatives in the metric
frame by the Cartesian derivatives of the normal and the connection.
The derivative of the first derivative slot contributes a second
connection term.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedNormal
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
open SelectedCartesian (firstLength secondLength second core outer FirstBounds)
open ForcedStrip (Datum Types Phase)

open SelectedCartesian (on_axes gamma gamma_deriv unit_norm second_formula)

theorem root_sum {f : Fin 3 → ℝ} {a : ℝ} (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f i ≤ a) :
    √(∑ i, f i ^ 2) ≤ 3*a :=
  (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => hf i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hf i⟩).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i).trans_eq (by simp))

theorem length_le {G : RicciCoordinates.Mat 3} (hc : EntireGraph.Comparable G) (v : Ambient) :
    length G v ≤ 2 * ‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,((hc v).2).trans (by nlinarith [sq_nonneg ‖v‖])⟩

theorem frame_le {c : Choices} {A : Setup c} {p : Parameters A} (D : CutoffInput p) (x : Ambient) (i : Fin 3) : ‖frame (D.g x) i‖ ≤ 2 := by
  refine (LapseCoefficients.euclidean ((Annulus.Auxiliary.elliptic D).bounds x) _).trans_eq ?_
  rw [length,frame,Continuity.frame_pairing (D.positive x),real_inner_self_eq_norm_sq,
    Sobolev.norm_axis,one_pow,Real.sqrt_one,mul_one]

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm CL A : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed} {τ : Types} {P : Phase}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "V" => r.N w
local notation "Y" => r.cartesian.nabla V
local notation "F" => firstLength M V
local notation "Z" => secondLength M V
local notation "L" => Low.symbolLength D.g
local notation "T" => Low.symbols D.g
local notation "d₁" => classicalGradient V
local notation "d₂" => classicalGradient (classicalGradient V)
local notation "dΓ" => classicalGradient T

def mass (x : Ambient) := ‖d₁ x‖ + L x
def majorant (x : Ambient) := ‖d₂ x‖ + ‖dΓ x‖ + (mass r w x)^2

theorem mass_nonneg (x : Ambient) : 0 ≤ mass r w x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem covariant_axis (x : Ambient) (i : Fin 3) :
    ‖Y x (axis i)‖ ≤ 18 * mass r w x := by
  have hp : 0 ≤ L x := norm_nonneg _
  rw [Double.Metric.nabla_apply]
  refine (norm_add_le ..).trans ((add_le_add (PiLp.norm_apply_le (d₁ x) i)
    ((gamma r x i _).trans (mul_le_mul_of_nonneg_left (unit_norm r w x) (by positivity)))).trans ?_)
  unfold mass
  linarith [norm_nonneg (d₁ x)]

theorem covariant (x v : Ambient) :
    ‖Y x v‖ ≤ 54 * mass r w x * ‖v‖ :=
  (on_axes _ (covariant_axis r w x) v).trans_eq (by ring)

theorem first_bound (x : Ambient) : F x ≤ 648 * mass r w x := by
  have hp := mass_nonneg r w x
  rw [firstLength]
  refine (root_sum (a := 216 * mass r w x) (fun _ => Real.sqrt_nonneg _) (fun i => ?_)).trans_eq
    (by ring)
  refine (length_le ((Annulus.Auxiliary.elliptic D).bounds x) _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((covariant r w x _).trans
    (mul_le_mul_of_nonneg_left (frame_le D x i) (by positivity))) (by norm_num)).trans_eq (by ring)

theorem second_axis (x : Ambient) (a i : Fin 3) :
    ‖second M V x (axis a) (axis i)‖ ≤ 1000 * majorant r w x := by
  let G := r.cartesian.Γ x
  let H := fderiv ℝ r.cartesian.Γ x
  let e := fun i : Fin 3 => (axis i : Ambient)
  have he : second M V x (e a) (e i) =
      d₂ x a i + (G (e i) (d₁ x a) + H (e a) (e i) (V x)) -
        Y x (G (e a) (e i)) + G (e a) (Y x (e i)) := by
    rw [second_formula r w]
    change _ = _ - G (e a) (Y x (e i)) + Y x (G (e a) (e i)) -
      (G (e i) (d₁ x a) + H (e a) (e i) (V x)) + _ - _ + _
    abel
  have hl : 0 ≤ L x := norm_nonneg _
  have hp := mass_nonneg r w x
  have hh : ‖d₂ x a i‖ ≤ ‖d₂ x‖ :=
    (PiLp.norm_apply_le (d₂ x a) i).trans (PiLp.norm_apply_le (d₂ x) a)
  have h₁ := (gamma r x i _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (d₁ x) a) (by positivity))
  have h₂ := (gamma_deriv r x a i _).trans
    (mul_le_mul_of_nonneg_left (unit_norm r w x) (by positivity))
  have hγ := gamma r x a (axis i)
  rw [Sobolev.norm_axis,mul_one] at hγ
  have h₃ := (covariant r w x _).trans (mul_le_mul_of_nonneg_left hγ (by positivity))
  have h₄ := (gamma r x a _).trans
    (mul_le_mul_of_nonneg_left (covariant_axis r w x i) (by positivity))
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add hh ((norm_add_le ..).trans (add_le_add h₁ h₂)))) h₃))
      h₄).trans ?_)
  unfold majorant mass
  nlinarith only [norm_nonneg (d₂ x),norm_nonneg (dΓ x),sq_nonneg ‖d₁ x‖,sq_nonneg (L x),
    mul_nonneg hl (norm_nonneg (d₁ x))]

theorem second_apply (x v z : Ambient) :
    ‖second M V x v z‖ ≤ 9000 * majorant r w x * ‖v‖ * ‖z‖ := by
  let G := r.cartesian.Γ x
  let A (a : Ambient) := fderiv ℝ Y x a + (G a).comp (Y x) - (Y x).comp (G a)
  let B := (fderiv ℝ Y x).flip z + G.flip (Y x z) - (Y x).comp (G.flip z)
  have hb (i : Fin 3) : ‖B (axis i)‖ ≤ 3 * (1000 * majorant r w x) * ‖z‖ :=
    on_axes (A (axis i)) (second_axis r w x i) z
  exact (on_axes B hb v).trans_eq (by ring)

theorem second_bound (x : Ambient) : Z x ≤ 648000 * majorant r w x := by
  have hp : 0 ≤ majorant r w x := by unfold majorant; positivity
  let a := 72000 * majorant r w x
  let f (i j) := r.cartesian.length x
    (second M V x (frame (D.g x) i) (frame (D.g x) j))
  have hf (i j : Fin 3) : f i j ≤ a := by
    refine (length_le ((Annulus.Auxiliary.elliptic D).bounds x) _).trans ?_
    exact (mul_le_mul_of_nonneg_left ((second_apply r w x _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (frame_le D x i) (by positivity)) (frame_le D x j)
        (norm_nonneg _) (by positivity))) (by norm_num)).trans_eq (by unfold a; ring)
  let b := fun i => √(∑ j, (f i j)^2)
  have hb (i : Fin 3) : b i ≤ 3*a := root_sum (fun _ => Real.sqrt_nonneg _) (hf i)
  refine le_trans (b := √(∑ i, b i^2)) ?_
    ((root_sum (fun _ => Real.sqrt_nonneg _) hb).trans_eq (by unfold a; ring))
  have hsq (i) : b i ^ 2 = ∑ j, (f i j)^2 := Real.sq_sqrt (by positivity)
  simp_rw [hsq]
  exact le_rfl

end Curvature.Initial.SelectedNormal
