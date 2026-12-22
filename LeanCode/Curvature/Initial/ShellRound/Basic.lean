import Curvature.Initial.ShellInverse

/-!
# Cartesian and round components on a shell

Use each ordered Cartesian derivative and every ordered round
frame slot, including the unique empty word in order zero.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

def component (V : Seed) (w : Sphere) {l : ℕ} (a : Fin l → Fin 2) (x : Ambient) :=
  Coercivity.jet (fun z => V (x,z)) l w.val (fun i => (frame w (a i)).val)

def entry (V : Seed) (w : Sphere) {j l : ℕ} (b : Fin j → Fin 3)
    (a : Fin l → Fin 2) (x : Ambient) :=
  directional (List.ofFn (axis ∘ b)) (component V w a) x

def length (V : Seed) (w : Sphere) (j l : ℕ) (x : Ambient) :=
  √(∑ b : Fin j → Fin 3, ∑ a : Fin l → Fin 2, entry V w b a x ^ 2)

theorem component_zero (V : Seed) (w : Sphere) (a : Fin 0 → Fin 2) (x : Ambient) :
    component V w a x = V (x,w) := Coercivity.jet_zero ..

theorem component_one (V : Seed) (w : Sphere) (a : Fin 1 → Fin 2) (x : Ambient) :
    component V w a x =
      fderiv ℝ (Coercivity.ext (fun z => V (x,z))) w.val (frame w (a 0)).val :=
  Coercivity.jet_first ..

theorem entry_zero (V : Seed) (w : Sphere) (b : Fin 0 → Fin 3)
    (a : Fin l → Fin 2) (x : Ambient) :
    entry V w b a x = component V w a x := rfl

theorem entry_le_length (V : Seed) (w : Sphere) (b : Fin j → Fin 3)
    (a : Fin l → Fin 2) (x : Ambient) :
    |entry V w b a x| ≤ length V w j l x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun a => entry V w b a x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun b => ∑ a : Fin l → Fin 2, entry V w b a x ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ _))

end Curvature.Initial.ShellRound
