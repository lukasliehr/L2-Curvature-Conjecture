import Curvature.Graph.Ordered.Construction

/-!
# Smooth ordered maximal graphs at one weight

Theorem 28.15. Choose the weight before the higher caps and before
the family. The choice of branch includes its actual weak equation
on the common rectangle. Its joint representative, graph clock and
classical trace are given by `Solution.joint`, `clock` and `trace`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Weighted.Elliptic (JacobiData)
open Weighted.Elliptic.JacobiData (potential)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open SmoothMap (rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open scoped Curvature.Graph.Ordered.Banach

theorem ordered (Z : Plan L Λ M) {B₂ B₃ : ℝ} (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    ∃ p : Parameters Z, ∀ {B : ℕ → ℝ}, B 2 = B₂ → B 3 = B₃ →
      1 ≤ p.C.{u,v} B ∧ 0 < p.ρ₁ ∧ 0 < p.width.{u,v} B ∧ p.width.{u,v} B ≤ T Z/4/2 ∧
        ∀ {A : Type u} {P : Input L A Λ M B} (O : Output Z P) (α : A),
          Nonempty (Solution p O α) := by
  let p := Parameters.choose Z h₂ h₃
  refine ⟨p,?_⟩
  intro B he hf
  exact ⟨p.C_ge.{u,v} B,p.ρ₁_pos,p.width_pos.{u,v} B,p.width_le.{u,v} B,
    fun {_ P} O α => solution p O α (Parameters.member Z h₂ h₃ he hf P α)⟩

namespace Solution
variable {A : Type u} {P : Input L A Λ M B}
    {p : Parameters Z} {O : Output Z P} {α : A} (s : Solution p O α)

theorem branch : s.data.branch 0 = 0 ∧
    ContDiffOn ℝ ∞ s.data.branch (Ioo (-(p.width.{u,v} B)) (p.width.{u,v} B)) :=
  ⟨s.data.vanish,s.data.smooth_aG s.regular p.cJ⟩

theorem estimates {t : ℝ} (ht : |t| < p.width.{u,v} B) :
    let v := s.data.branch t
    let C := p.C.{u,v} B
    let F := field p O α s.d
    ‖v‖ ≤ p.closedRadius.{u,v} B ∧ F (pair t v) = 0 ∧
    (∀ w, ‖w‖ ≤ p.closedRadius.{u,v} B → F (pair t w) = 0 → w = v) ∧
    (Rectangle.Dy F t v).IsInvertible ∧ ‖(Rectangle.Dy F t v).inverse‖ ≤ 2*C ∧
    ‖v‖ ≤ 2*C ^ 2*|t| ∧ ‖deriv s.data.branch t‖ ≤ 2*C ^ 2 ∧
    ∀ x, p.cJ/2 ≤ 1 + rep p.D p.range s.d (deriv s.data.branch t) x :=
  s.data.branch_spec s.regular p.margin.1 s.initial (evaluation Z p.D p.range s.d)
    (fun x => (evaluation_bound Z p.D p.range s.d x).trans (p.bounds.{u,v} B).2.1) s.margin ht

end Solution
end Curvature.Graph.Ordered
