import Curvature.Initial.ShellMixed.Interior

/-!
# A common bound for all space, time and angular words at the top centre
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

open ShellEquation (Ω Λ)
open ShellAngular (family r v second)
open Parabolic.Interior.Mixed (budget budget_le budget_nonneg)

def total (A B C : ℕ → ℝ) (n : ℕ) := 1 + budget A n + budget B n + budget C n

theorem total_one (A B C : ℕ → ℝ) (n : ℕ) : 1 ≤ total A B C n := by
  unfold total
  linarith only [budget_nonneg A n,budget_nonneg B n,budget_nonneg C n]

variable {η d CL CG : ℝ} {g k : Field} (U : Strip.Uniform η d CL CG g k)
    (i : Index) {a : Plane} {z : Event} {A B C : ℕ → ℝ}

theorem top (ha : a ∈ Λ) (hz : z ∈ Ω) (hη : 0 ≤ η)
    (h₀ : ∀ s : Word, |jet s (fun y => r U i y a) z| ≤ A s.length * η)
    (h₁ : ∀ j, ∀ s : Word, |jet s (v U i a j) z| ≤ B s.length * η)
    (h₂ : ∀ j l, ∀ s : Word, |jet s (second U i a j l) z| ≤ C s.length * η)
    {n m : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value (a,z)) (total A B C n * η) := by
  have ha₀ := budget_nonneg A n
  have hb₀ := budget_nonneg B n
  have hc₀ := budget_nonneg C n
  refine restricted U i ha hz (fun s hl => (h₀ s).trans ?_)
    (fun j s hl => (h₁ j s).trans ?_) (fun j l s hl => (h₂ j l s).trans ?_)
  · unfold total
    exact mul_le_mul_of_nonneg_right ((budget_le A (hl.trans hm)).trans (by linarith)) hη
  · unfold total
    exact mul_le_mul_of_nonneg_right ((budget_le B (hl.trans hm)).trans (by linarith)) hη
  · unfold total
    exact mul_le_mul_of_nonneg_right ((budget_le C (hl.trans hm)).trans (by linarith)) hη

theorem cylinder_top
    (ha : a ∈ Λ) (hi : Q z ℓ ⊆ Ω) (hη : 0 ≤ η)
    (h₀ : ∀ s : Word, ∀ x ∈ Q z (ℓ/2), |jet s (fun y => r U i y a) x| ≤ A s.length * η)
    (h₁ : ∀ j, ∀ s : Word, ∀ x ∈ Q z (ℓ/4), |jet s (v U i a j) x| ≤ B s.length * η)
    (h₂ : ∀ j l, ∀ s : Word, ∀ x ∈ Q z (ℓ/8),
      |jet s (second U i a j l) x| ≤ C s.length * η)
    {n m : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value (a,z)) (total A B C n * η) :=
  top U i ha (hi (OverlapCylinder.center_mem z)) hη
    (fun s => h₀ s z (center z _ half.le)) (fun j s => h₁ j s z (center z _ quarter.le))
    (fun j l s => h₂ j l s z (center z _ (by norm_num [ℓ]))) hm

end Curvature.Initial.ShellMixed
