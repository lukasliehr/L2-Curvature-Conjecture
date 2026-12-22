import Curvature.Optical.Bootstrap.Resolvent.Comparison.Words
import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.EnergySpace.Result

/-!
# A common energy comparison for the two real summands

For `st:fd112-2:resolvent` the real covector and tensor energies use
the Hodge weak gradient in the parallel list. A trace-free field has
the same ambient list and square sum. The scalar pair uses the direct
sum of the two scalar bundles, so neither entry acquires a covector
connection. The constants include both differentiated types.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Massive.EnergySpace (Leaves Intrinsic constant fixed intrinsic_iff components_iff
  weak_energy smoothCost)
open Sobolev (Gradient)
open Heat (Profiles)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def gradientEnergy (g : PlaneEvent → Gradient 2 (ListSpace r)) :=
  A.setting.energy (gradientWords r ∘ g)

abbrev PairData (u : PlaneEvent → X) :=
  Intrinsic (Leaves.ofFace A.massive) A.small (ListType.scalars A.family).bundle (pairWords ∘ u)

open scoped Classical in
def pairEnergy (u : PlaneEvent → X) :=
  if hu : Nonempty (PairData A u) then (Classical.choice hu).size else ⊤

theorem pairEnergy_eq {u : PlaneEvent → X} (d : PairData A u) :
    pairEnergy A u = d.size := by
  have h : Nonempty (PairData A u) := ⟨d⟩
  rw [pairEnergy,dif_pos h]
  exact (Classical.choice h).congr (fun _ _ => rfl) d EventuallyEq.rfl

def scalarCost (K₀ : ℝ) :=
  Massive.EnergySpace.cost (massiveCost K₀) (fun _ : Fin 2 => 0) (fun _ => 0)

def energyCost (K₀ : ℝ) :=
  let c := smoothCost (4 * massiveCost K₀)
  max 1 (max (scalarCost K₀) (max (c 1) (max (c 2) (c 3))))

theorem energyCost_one (K₀ : ℝ) : 1 ≤ energyCost K₀ := le_max_left _ _

private theorem increase {a b : ℝ} {x y : ℝ≥0∞} (h : a ≤ b)
    (hx : x ≤ ENNReal.ofReal a * y ∧ y ≤ ENNReal.ofReal a * x) :
    x ≤ ENNReal.ofReal b * y ∧ y ≤ ENNReal.ofReal b * x :=
  ⟨hx.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _),
    hx.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)⟩

private theorem list_comparison (hr : r = 1 ∨ r = 2 ∨ r = 3) (f : PlaneEvent → ListSpace r) :
    energy s f ≤ ENNReal.ofReal (energyCost K₀) * A.setting.energy f ∧
      A.setting.energy f ≤ ENNReal.ofReal (energyCost K₀) * energy s f := by
  refine increase ?_ (weak_energy (Leaves.ofFace A.massive) A.small f)
  refine le_max_of_le_right (le_max_of_le_right ?_)
  rcases hr with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  exact le_max_of_le_right (le_max_right _ _)

theorem tensor_comparison (hr : r = 1 ∨ r = 2) (f : PlaneEvent → ListSpace r) :
    energy s f ≤ ENNReal.ofReal (energyCost K₀) * A.setting.energy f ∧
      A.setting.energy f ≤ ENNReal.ofReal (energyCost K₀) * energy s f :=
  list_comparison A (hr.imp_right Or.inl) f

theorem gradient_comparison (hr : r = 1 ∨ r = 2)
    (g : PlaneEvent → Gradient 2 (ListSpace r)) :
    energy s g ≤ ENNReal.ofReal (energyCost K₀) * gradientEnergy A g ∧
      gradientEnergy A g ≤ ENNReal.ofReal (energyCost K₀) * energy s g := by
  have h := list_comparison A (r := r+1) (by omega) (gradientWords r ∘ g)
  rw [energy_isometry] at h
  exact h

theorem pair_comparison (u : PlaneEvent → X) :
    energy s u ≤ ENNReal.ofReal (energyCost K₀) * pairEnergy A u ∧
      pairEnergy A u ≤ ENNReal.ofReal (energyCost K₀) * energy s u := by
  let D := Leaves.ofFace A.massive
  let R := (ListType.scalars A.family).bundle
  have hR : constant (D.family A.small) R := fun _ _ => rfl
  have hc : scalarCost K₀ ≤ energyCost K₀ := le_max_of_le_right (le_max_left _ _)
  apply increase hc
  rw [← energy_isometry pairWords u]
  by_cases hu : Nonempty (PairData A u)
  · obtain ⟨d⟩ := hu
    rw [pairEnergy_eq A d]
    obtain ⟨e,_,_,_,hb⟩ := d.components hR
    exact ⟨d.euclidean hR,hb.trans (mul_le_mul_right (e.energy_bounds A.duration).1 _)⟩
  have hn : ¬ Sharp.Euclidean.InEnergy s (pairWords ∘ u) := by
    intro he
    exact hu ((intrinsic_iff D A.small R _ hR).mpr
      ⟨EventuallyEq.rfl,(components_iff A.duration).mp he⟩)
  have hp : 0 < scalarCost K₀ := Massive.EnergySpace.cost_pos _ _ _
  rw [pairEnergy,dif_neg hu,Sharp.Euclidean.energy_outside hn,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  exact ⟨le_rfl,le_rfl⟩

end Curvature.Optical.Bootstrap.Resolvent
