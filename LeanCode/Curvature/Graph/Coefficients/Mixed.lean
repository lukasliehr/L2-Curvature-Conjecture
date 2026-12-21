import Curvature.Graph.Coefficients

/-!
# Mixed time and slope partials

For Lemma 28.22, read any word of unit directions, in particular
the time axis and the three coordinate directions in the slope
variable. Moving any one time letter to the inside selects the
stronger estimate for the lower term.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open Einstein (Sym)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (Jet)
local notation "I" => 𝓘(ℝ,X)
open scoped Curvature.Graph.SmoothMap Curvature.Graph.CoefficientFormula

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

open CoefficientFormula (leading lower)
open Sobolev (directional)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

theorem mixed {A : Type u} {P : Input L A Λ M B} (O : Output Z P)
    (α : A) (i : Strip.Index Z) {x : X} {z : Point} (hx : x ∈ Labels.extended Z.selection i)
    (ht : z.1 ∈ Strip.times Z) (hp : ‖z.2‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (l : List Point) (hl : ∀ a ∈ l, ‖a‖ ≤ 1) (hm : l.length ≤ m) :
    ‖directional l (leading O α i x) z‖ ≤ cost.{u,v} Z B m ∧
    ‖directional l (lower O α i x) z‖ ≤ cost.{u,v} Z B m *
      (Envelopes.H O α i m x + if (1,0) ∈ l then 0 else Strip.maximum O α i 1 x) := by
  classical
  let s : Sample.{u,v} Z B m := ⟨A,B,fun _ _ _ => rfl,P,O,α,i,x,hx,z,ht,hp⟩
  have ha : ContDiffAt ℝ ∞ (leading O α i x) z := Sample.principal_control.smooth s
  have hb : ContDiffAt ℝ ∞ (lower O α i x) z := Sample.remainder_control.smooth s
  obtain ⟨h₁,h₂,_⟩ := estimate O α i hx ht hp hm
  refine ⟨(directional_bound ha hl).trans h₁,?_⟩
  split_ifs with he
  · rw [add_zero]
    have hn : l.length-1+1 ≤ m := by
      have hh := List.length_pos_of_mem he
      omega
    exact (time_letter hb hl he).trans
      ((estimate O α i hx ht hp (show l.length-1 ≤ m by omega)).2.2 hn)
  · exact (directional_bound hb hl).trans h₂

end Curvature.Graph.Coefficients
