import Curvature.Initial.ShellMixed.Center
import Curvature.Initial.ShellEquation

/-!
# Successive interior estimates for the first and second parameter variations
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellMixed
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Parabolic.Interior (Event Q Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet)
open Sobolev (directional axis)
open OverlapCylinder (ℓ ell_pos)
open Local.Rotation (Index)
open InverseJets (Target Slot space marked Restricted)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ShellEquation (Ω Λ base)
open ShellAngular (family r v second)
open ShellComposition (principal drift zeroth)
variable {η d CL CG M : ℝ} {g k : Field} (U : Strip.Uniform η d CL CG g k)
    (i : Index) {a : Plane} {z : Event} {K L : ℕ → ℝ}
local notation "φ" => base U i a
local notation "A" => principal g i a φ
local notation "V" => drift g k i a φ
local notation "c₀" => zeroth g k i a φ
local notation "F" => ShellComposition.first g k i a φ
local notation "G" => ShellComposition.second g k i a φ
local notation "v₁" => v U i a
local notation "v₂" => second U i a

structure Control (U : Strip.Uniform η d CL CG g k) (i : Index) (a : Plane) (z : Event)
    (M : ℝ) (K : ℕ → ℝ) : Prop where
  size : η ∈ Ioc 0 1
  angle : a ∈ Λ
  inside : Q z ℓ ⊆ Ω
  elliptic : ∀ x ∈ Q z (ℓ/2), Elliptic (principal g i a (base U i a) x)
  value : ∀ x ∈ Q z (ℓ/2), ∀ j, |v U i a j x| ≤ M*η ∧ ∀ l, |second U i a j l x| ≤ M*η
  linear : ∀ s : Word, ∀ x ∈ Q z (ℓ/2),
    coefficient (principal g i a (base U i a)) (drift g k i a (base U i a))
      (zeroth g k i a (base U i a)) s x (K s.length) ∧
    ∀ j, |jet s (ShellComposition.first g k i a (base U i a) j) x| ≤ K s.length * η

variable {U i}
namespace Control

variable (H : Control U i a z M K)
include H

theorem smaller : Q z (ℓ/2) ⊆ Ω :=
  (Parabolic.Interior.subset z half.le (half_le_self ell_pos.le)).trans H.inside

theorem first (j : Fin 2) (s : Word) (x : Event) (hx : x ∈ Q z (ℓ/4)) :
    |jet s (v₁ j) x| ≤ firstCost M K s.length * η := by
  have he := ShellEquation.first U i H.angle j
  have ht := estimate (M := M) (K := K) half H.size H.smaller he.state he.matrix
    he.vector he.scalar he.source he.equation H.elliptic (fun y hy => (H.value y hy j).1)
    (fun t y hy => (H.linear t y hy).1) (fun t y hy => (H.linear t y hy).2 j) s x
  rw [show ℓ/2/2 = ℓ/4 by ring] at ht
  exact ht hx

theorem twice (j l : Fin 2)
    (hF : ∀ s : Word, ∀ x ∈ Q z (ℓ/4), |jet s (G j l (v₁ j) (v₁ l)) x| ≤ L s.length * η)
    (s : Word) (x : Event) (hx : x ∈ Q z (ℓ/8)) :
    |jet s (v₂ j l) x| ≤ secondCost M K L s.length * η := by
  have he := ShellEquation.second U i H.angle j l
  have hm := quarter_inside z
  have ht := estimate (M := M) (K := fun n => max (K n) (L n))
    quarter H.size (hm.trans H.smaller) he.state he.matrix he.vector he.scalar he.source
    he.equation (fun y hy => H.elliptic y (hm hy))
    (fun y hy => (H.value y (hm hy) j).2 l)
    (fun t y hy => (H.linear t y (hm hy)).1.mono (le_max_left ..))
    (fun t y hy => (hF t y hy).trans (mul_le_mul_of_nonneg_right (le_max_right ..) H.size.1.le))
    s x
  rw [show ℓ/4/2 = ℓ/8 by ring] at ht
  exact ht hx

theorem combine {D : ℕ → ℝ}
    (h₀ : ∀ s : Word, ∀ x ∈ Q z (ℓ/2), |jet s φ x| ≤ D s.length * η)
    (hF : ∀ j l : Fin 2, ∀ s : Word, ∀ x ∈ Q z (ℓ/4),
      |jet s (G j l (v₁ j) (v₁ l)) x| ≤ L s.length * η)
    {n m : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value (a,z))
      (total D (firstCost M K) (secondCost M K L) n * η) :=
  cylinder_top U i H.angle H.inside H.size.1.le h₀ H.first
    (fun j l => H.twice j l (hF j l)) hm

end Control

end Curvature.Initial.ShellMixed
