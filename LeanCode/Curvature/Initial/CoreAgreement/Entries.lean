import Curvature.Initial.CoreAgreement.Cartesian

/-!
# A common bound for the Cartesian entries

The connection is measured in the second norm against the bounded
first normal variation. With the shape variation use the product of
the two fourth norms. The square of the size is absorbed by ε ≤ 1.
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

open ForcedStrip.FirstNormal.Half (twoSlots)

def valueCost (CL : ℝ) := First.constant CL * volumeCost 2
def lapseCost (CL : ℝ) := 2 * (densityCost 2 * (FirstNormal.gradientCost CL * First.constant CL) +
  densityCost 2 * (4 * First.constant CL))
def normalCost (CL : ℝ) := 4 * (densityCost 2 * First.constant CL) +
  (27 * (First.constant CL + 1)) * (densityCost 2 * (8*CL))
def shapeCost (CL : ℝ) := 4 * (densityCost 2 * First.constant CL)
def derivativeCost (CL : ℝ) := 8 * (densityCost 2 * First.constant CL) + 216 *
  ((densityCost 4 * (8*CL)) * (densityCost 4 * (8 * (CL^2 * First.constant CL))))

def entryCost (CL : ℝ) := max 1 (max (valueCost CL) (max (lapseCost CL) (max (normalCost CL)
  (max (shapeCost CL) (derivativeCost CL)))))

def constant (CL : ℝ) := 54 * entryCost CL

theorem entry_one (CL : ℝ) : 1 ≤ entryCost CL := le_max_left ..

theorem constant_one (CL : ℝ) : 1 ≤ constant CL :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (entry_one CL)

theorem Bound.abs {f : Ambient → ℝ} (h : Bound q f C ε) :
    Bound q (fun x => |f x|) C ε := by
  simp only [← Real.norm_eq_abs]
  exact ⟨h.positive,h.measurable.norm,by rw [eLpNorm_norm]; exact h.estimate⟩

variable (H : Datum τ CL ε g k F) (hs : ε ≤ First.threshold CL)
    (hi : core ⊆ F.inside w) (d : Direction w)
local notation "V" => F.v w g d
local notation "W'" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "A₁" => First.constant CL

private theorem to_strip (hi : core ⊆ F.inside w) : core ⊆ F.S w := fun _ hx => (hi hx).1

include H hs hi

theorem lapse_value : Via V (entryCost CL) ε := by
  refine (Via.point (First.constant_pos H.ambient.constant).le H.ambient.positive.le
    (f := V) (fun x hx => v_point H hs d (hi hx).1)).enlarge ?_ H.ambient.positive.le
  exact (le_max_left ..).trans (le_max_right ..)

theorem lapse_partial (j : Fin 3) :
    Via (fun x => fderiv ℝ V x (axis j)) (entryCost CL) ε := by
  have he := H.ambient.positive.le
  have hb := ((dPv_bound H hs (to_strip hi) d).add (Nv_bound H hs (to_strip hi) d).abs
    (by norm_num) he).scale (by norm_num : (0:ℝ) ≤ 2)
  have hc : lapseCost CL ≤ entryCost CL :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  exact Via.enlarge ⟨_,hb,fun _ hx => lapse_entry H d (hi hx) j⟩ hc he

theorem normal_value (i : Fin 3) : Via (fun x => (W' x - d.e) i) (entryCost CL) ε := by
  have hc : valueCost CL ≤ entryCost CL := (le_max_left ..).trans (le_max_right ..)
  refine Via.enlarge (Via.point (First.constant_pos H.ambient.constant).le H.ambient.positive.le
    ?_) hc H.ambient.positive.le
  exact fun _ hx => (PiLp.norm_apply_le _ _).trans (W_point H hs d (hi hx).1)

theorem normal_partial (j i : Fin 3) :
    Via (fun x => fderiv ℝ (fun y => (W' y - d.e) i) x (axis j)) (entryCost CL) ε := by
  have he := H.ambient.positive.le
  have ha := First.constant_pos H.ambient.constant
  have h₁ := (dW_bound H hs (to_strip hi) d).scale (by norm_num : (0:ℝ) ≤ 4)
  have h₂ := (symbol_bound H (to_strip hi) (q := 2) (.inl rfl)).scale
    (by positivity : 0 ≤ 27 * (A₁ + 1))
  have hc : normalCost CL ≤ entryCost CL :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  exact Via.enlarge ⟨_,h₁.add h₂ (by norm_num) he,fun _ hx =>
    vector_entry H hs d (hi hx) i j⟩ hc he

theorem shape_value (i j : Fin 3) :
    Via (fun x => T x (twoSlots (i,j))) (entryCost CL) ε := by
  have hc : shapeCost CL ≤ entryCost CL :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..))))
  exact Via.enlarge ⟨_,(T_bound H hs (to_strip hi) d).scale (by norm_num : (0:ℝ) ≤ 4),
    fun x _ => tensor_value H d x i j⟩ hc H.ambient.positive.le

theorem shape_partial (a i j : Fin 3) :
    Via (fun x => fderiv ℝ (fun y => T y (twoSlots (i,j))) x (axis a)) (entryCost CL) ε := by
  have he := H.ambient.positive.le
  have h₁ := (dT_bound H hs (to_strip hi) d).scale (by norm_num : (0:ℝ) ≤ 8)
  have h₂ := ((symbol_bound H (to_strip hi) (q := 4) (.inr rfl)).product
    (T_four H hs (to_strip hi) d) ⟨H.ambient.positive,H.ambient.unit⟩).scale
      (by norm_num : (0:ℝ) ≤ 216)
  have hc : derivativeCost CL ≤ entryCost CL :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..))))
  exact Via.enlarge ⟨_,h₁.add h₂ (by norm_num) he,fun _ hx =>
    tensor_entry H d (hi hx) a i j⟩ hc he

end Curvature.Initial.CoreAgreement
