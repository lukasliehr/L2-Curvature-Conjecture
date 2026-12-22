import Curvature.Optical.Bootstrap.GraphSource.Quadratic

/-!
# The explicit first-block Bianchi error

The two star terms use (y,−x) on a pair (x,y). In the first of
those terms the incoming torsion is minus kappaBar. Every product
has a continuous L^(4/3) path and the bulk bound is quadratic
with a constant fixed before the input.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second sigma betaBar)

def flipIndex (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
def orientation (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def errorEntry (i : Fin 2) (z : PlaneEvent) :=
  weighted A A.setting.defect (betaBar A.setting i) z +
    (-1:ℝ) • weighted A A.tau (betaBar A.setting i) z +
    (2:ℝ) • (∑ j, weighted A (second A.setting A.HBar i j) (first A.setting A.setting.β j) z) +
    (3:ℝ) • weighted A (first A.setting A.setting.kappaBar i) A.setting.ρ z +
    (-3 * orientation i) • weighted A (first A.setting A.setting.kappaBar (flipIndex i))
      (sigma A.setting) z +
    weighted A (first A.setting A.v i) A.setting.ρ z +
    (-orientation i) • weighted A (first A.setting A.v (flipIndex i)) (sigma A.setting) z

def loss (K₀ : ℝ) (i : Fin 2) :=
  let pair := mulCost K₀ (factorCost K₀ 2 (Low.hatCost K₀ (Low.incomingCost K₀)))
  let d := mulCost K₀ (factorCost K₀ 0 (faceCost K₀))
  let t := mulCost K₀ (factorCost K₀ 0 (Low.traceCost₂ K₀ (Low.flat K₀ 2)))
  let k := mulCost K₀ (factorCost K₀ 1 (faceCost K₀))
  let v := mulCost K₀ (factorCost K₀ 1
    (Massive.EnergySpace.smoothCost (traceCost K₀) 1 * Low.vCost K₀))
  let add := fun x y : ℝ => |x| + |y|
  let x := add d (‖(-1:ℝ)‖ * t)
  let y := add x (‖(2:ℝ)‖ * (|pair| + |pair|))
  let z := add (add y (‖(3:ℝ)‖ * k)) (‖-3 * orientation i‖ * k)
  add (add z v) (‖-orientation i‖ * v)

theorem entry_bound (i : Fin 2) :
    Quadratic s η (errorEntry A i) (loss K₀ i) := by
  have hd := scalar_factor A A.defect_smooth
    ((le_trans (le_trans le_self_add le_self_add) A.defect) :
      A.setting.energy (A.setting.list (scalarField A.setting.defect)) ≤ ENNReal.ofReal (faceCost K₀ * η))
  have ht := scalar_factor A (Low.scalar_smooth A.setting.τ_smooth) A.tau_energy
  have hk := first_factor A A.setting.kappaBar_smooth
    ((le_trans (le_trans le_self_add le_self_add) A.kappaBar) :
      A.setting.energy (A.setting.list A.setting.kappaBar) ≤ ENNReal.ofReal (faceCost K₀ * η))
  have hv := first_factor A A.v_smooth A.v_energy
  have hh := second_factor A (A.removed_smooth A.incoming_smooth A.tauBar_smooth) A.HBar_energy
  have h₁ := (weighted_bound A hd (betaBar_input A i)).add
    ((weighted_bound A ht (betaBar_input A i)).scale (-1))
  have h₂ := h₁.add ((Quadratic.sum (fun j => weighted_bound A (hh i j) (beta_input A j))).scale 2)
  have h₃ := (h₂.add ((weighted_bound A (hk i) (rho_input A)).scale 3)).add
    ((weighted_bound A (hk (flipIndex i)) (sigma_input A)).scale (-3 * orientation i))
  exact (h₃.add (weighted_bound A (hv i) (rho_input A))).add
    ((weighted_bound A (hv (flipIndex i)) (sigma_input A)).scale (-orientation i))

def slot (i : Fin 2) : ℝ →L[ℝ] W₁ :=
  ((insert i).restrictScalars ℝ).comp Complex.ofRealCLM

def error (z : PlaneEvent) := ∑ i, slot i (errorEntry A i z)

def errorCost (K₀ : ℝ) := |‖slot 0‖ * loss K₀ 0| + |‖slot 1‖ * loss K₀ 1|

theorem error_bound : Remainder s (error A) (ENNReal.ofReal (errorCost K₀ * η^2)) :=
  Quadratic.sum fun i => (entry_bound A i).map (slot i)

theorem error_eq (z : PlaneEvent) :
    error A z = WithLp.toLp 2 (0,WithLp.toLp 2 fun i => (errorEntry A i z : ℂ)) := by
  rw [error,Fin.sum_univ_two]
  apply Massive.W₁_ext <;> simp [slot,insert]

end Curvature.Optical.Bootstrap.GraphSource
