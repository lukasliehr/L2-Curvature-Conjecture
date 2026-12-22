import Curvature.Initial.TrialCurvature.Riccati
import Curvature.Initial.TrialCurvature.Slots

/-!
# All slots involving the normal

Combine the normal differentiating slot with the two identities for
normal value slots. The projected ambient frame need not be a basis
of a leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Module Manifold IsManifold
open scoped Manifold
open PrefixTilt.Model (level fr ortho normal_eq theta_eq projection_eq lapse_eq)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "I" => 𝓘(ℝ,Ambient)
local notation "D" => level h
local notation "GM" => Local.ambient g
local notation "φ" => GraphExtension.time c (plus f)
local notation "NM" => LocalLevels.normal GM φ
local notation "aM" => LocalLevels.lapse GM φ
local notation "ΠM" => LocalLevels.proj GM φ
local notation "χ" => Propagation.shape c g (plus f)
local notation "N" => GraphExtension.normal c g (plus f)

local notation "e" => fr h p
local notation "Y" => fun i => ΠM p (e i)
local notation "Dr" => Propagation.derivativeShape c g (plus f) p

theorem derivative_formula (_hw : w ∈ box b) (v z t : Ambient) :
    Dr v z t = Incoming.Slots.derivative g χ p v z t := by
  rfl

theorem first_formula (hw : w ∈ box b) (v z t : Ambient) :
    Dr v z t = firstSlot g χ p z t v := by
  rw [derivative_formula (c := c) (g := g) (f := f) hw]
  rfl

include h

theorem split (hw : w ∈ box b) (i j l : Fin 3) :
    Dr (e i) (e j) (e l) =
      Dr (Y i) (Y j) (Y l) + GM p (NM p) (e i) * Dr (NM p) (Y j) (Y l) +
      GM p (NM p) (e j) * Dr (e i) (NM p) (e l) +
      GM p (NM p) (e l) * Dr (e i) (Y j) (NM p) := by
  have h₁ : Dr (e i) (Y j) (Y l) =
      Dr (Y i) (Y j) (Y l) + GM p (NM p) (e i) * Dr (NM p) (Y j) (Y l) := by
    simp only [first_formula (c := c) (g := g) (f := f) hw]
    rw [LocalLevels.proj_apply GM φ p (e i),map_sub,map_smul,smul_eq_mul,sub_add_cancel]
  have h₂ : Dr (e i) (e j) (e l) = Dr (e i) (Y j) (e l) +
      GM p (NM p) (e j) * Dr (e i) (NM p) (e l) := by
    simp only [derivative_formula (c := c) (g := g) (f := f) hw]
    rw [LocalLevels.proj_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,sub_add_cancel]
  have h₃ : Dr (e i) (Y j) (e l) = Dr (e i) (Y j) (Y l) +
      GM p (NM p) (e l) * Dr (e i) (Y j) (NM p) := by
    simp only [derivative_formula (c := c) (g := g) (f := f) hw]
    rw [LocalLevels.proj_apply GM φ p (e l),map_sub,map_smul,smul_eq_mul,sub_add_cancel]
  linarith only [h₁,h₂,h₃]

include P he m

theorem unit_derivative (hw : w ∈ box b) (i : Fin 3) :
    let V := (level h).metric.vectorDerivative NM p (e i)
    √(GM p V V) ≤ 3 * Z w := by
  have hx := h.maps_original hw
  have ha : 3/4 ≤ aM p := by
    rw [lapse_eq h hx,h.lapse_at he hw]
    exact (m.lapse _ hw).1
  have hb := ((level h).prefix_acceleration hx ha).2.2
  rw [PrefixTilt.Model.da_eq h P he hw] at hb
  have hu : GM p (e i) (e i) = 1 := (ortho h p i i).trans (if_pos rfl)
  have hl := (level h).derivative_unit_le hx (e i) hu
  rw [tensor_size h P hw] at hl
  obtain ⟨_,hθ,_,_,hd,_⟩ := lower_terms P.cap g k f dt w
  exact hl.trans (by linarith only [hb,hθ,hd,lower_nonneg P.cap g k f dt w])

theorem theta_normal_bound (hw : w ∈ box b) (i : Fin 3) (z : TangentSpace I p)
    (hz : √(GM p z z) ≤ 1) :
    |(level h).theta p ((level h).metric.vectorDerivative NM p (e i)) z| ≤ 3 * R w := by
  have hh := (level h).metric.form_le (level h).theta p
    ((level h).metric.vectorDerivative NM p (e i)) z
  rw [tensor_size h P hw] at hh
  have hv := unit_derivative h P he m hw i
  have ht := (lower_terms P.cap g k f dt w).2.1
  have hn := lower_nonneg P.cap g k f dt w
  have hθ : 0 ≤ θ w := Real.sqrt_nonneg _
  refine hh.trans ((show _ ≤ Z w * (3 * Z w) * 1 from
    mul_le_mul (mul_le_mul ht hv (Real.sqrt_nonneg _) hn) hz (Real.sqrt_nonneg _)
      (by positivity)).trans ?_)
  linarith only [(forcing_terms P.cap g k f dt w).2.2.2.2.2]

set_option maxRecDepth 3400 in
theorem normal_remainder (hw : w ∈ box b) (i j l : Fin 3) :
    |Dr (e i) (e j) (e l)| ≤ |Dr (Y i) (Y j) (Y l)| + 506 * R w := by
  have hx := h.maps_original hw
  have hn (a : Fin 3) := LocalLevels.Data.NormalDerivatives.n_le D (ortho h p) hx a
  have h₁ : |Dr (NM p) (Y j) (Y l)| ≤ 500 * R w := by
    rw [← PrefixTilt.Model.theta_derivative h hx]
    exact ((congrArg abs ((level h).normalTheta_apply p (Y j) (Y l))).symm.trans_le
      (normal_tangent h P he m hw j l))
  have h₂ : |Dr (e i) (NM p) (e l)| ≤ 3 * R w := by
    have hd := (PrefixTilt.Model.theta_derivative h hx (e i) (NM p) (e l)).symm.trans
      (normal_left D hx (e i) (e l))
    rw [hd,abs_neg]
    refine theta_normal_bound h P he m hw i (e l) ?_
    rw [show GM p (e l) (e l) = 1 from (ortho h p l l).trans (if_pos rfl),Real.sqrt_one]
  have h₃ : |Dr (e i) (Y j) (NM p)| ≤ 3 * R w := by
    have hd := (PrefixTilt.Model.theta_derivative h hx (e i) (Y j) (NM p)).symm.trans
      (normal_right D hx (e i) (Y j))
    rw [hd,abs_neg]
    exact theta_normal_bound h P he m hw i (Y j) (projected_length h hw j)
  have hb (a : Fin 3) (z : ℝ) : |GM p (NM p) (e a) * z| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hn a)
  rw [split h hw]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl ((hb i _).trans h₁)))
      ((hb j _).trans h₂))) ((hb l _).trans h₃)).trans_eq (by ring))

end Curvature.Initial.TrialCurvature
