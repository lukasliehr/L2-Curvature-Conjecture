import Curvature.Exterior.GraphFields.Normal
import Curvature.Exterior.GraphJets.Bounds.State
import Curvature.Exterior.GraphJets.Model.Composition
import Curvature.Exterior.GraphJets.Levels

/-!
# Small state and normal defects on a graph

For `st:fd094-1:graph-fields`, retain the amplitude of the metric
defect in all derivatives, including the value. The comparison with
the flat state uses zero slope and the same orientation as the
comparison chart. Only the time-independent spatial jet is taken.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphFields

open Einstein (X Mat SpatialVector eta spacePart)
open GraphJets (state u slope Q₁)
open GraphJets.Coefficients (State)
open Interior (O)
open Optical.JetProducts (jet nonneg mono)
open Sobolev (axis)

variable {m : ℕ} {K L B τ : ℝ} {p : Parameters} {η M H t : ℝ} {f : Fields}
    {j : ℕ} {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
    {Y : ℝ × SpatialVector → SpatialVector}

def flat : State := (eta.val,0)

theorem defect (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))
    (hB : 0 ≤ B) (hg : jet m (fun w => (d.G (d.graph Y t w)).val - eta.val) z ≤ B*f.amplitude j)
    (hu : jet (m+2) (u d Y t) z ≤ K*f.enlarged η j) :
    jet m (fun w => state d Y t w - flat) z ≤ max B K * f.enlarged η j := by
  obtain ⟨ha,hb,_⟩ := GraphJets.sizes h
  have he := ha.trans hb
  have hG : ContDiffAt ℝ ∞ (fun w => (d.G (d.graph Y t w)).val - eta.val) z :=
    ((GraphJets.state_smooth d h ht).contDiffAt
      (isOpen_ball.mem_nhds hz)).fst.sub contDiffAt_const
  have hs := (GraphJets.slope_smooth h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hp := GraphJets.slope_jet h ht hz m
  rw [GraphJets.slopeFactor,one_mul] at hp
  have hpair := GraphJets.Bounds.jet_pair hG hs m
  have eq : (fun w => state d Y t w - flat) =
      fun w => ((d.G (d.graph Y t w)).val - eta.val,slope d Y t w) := by
    funext w
    simp [state,flat]
  rw [eq]
  exact hpair.trans (max_le
    (hg.trans (mul_le_mul (le_max_left _ _) hb ha (hB.trans (le_max_left _ _))))
    (hp.trans (((mono (Nat.le_succ (m+1))).trans hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he))))

theorem state_bound (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))
    (hd : jet m (fun w => state d Y t w - flat) z ≤ L) :
    jet m (state d Y t) z ≤ L + ‖flat‖ := by
  have hs := (GraphJets.state_smooth d h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  let Z₀ := fun _ : SpatialVector => flat
  have hs₀ : ContDiffAt ℝ ∞ Z₀ z := contDiffAt_const
  have hh := Optical.JetProducts.add (u := state d Y t - Z₀) (hs.sub hs₀) hs₀ m
  rw [sub_add_cancel,show jet m Z₀ z = ‖flat‖ from SymbolJets.constant m flat z] at hh
  exact hh.trans (add_le_add hd le_rfl)

structure Control (m : ℕ) (d : Comparison p η f j c τ M C)
    (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector) (P : ℝ) : Prop where
  height : jet (m+2) (u d Y t) z ≤ P * f.enlarged η j
  state_le : jet m (state d Y t) z ≤ P
  derivative : jet m (Q₁ d Y t) z ≤ P * f.enlarged η j
  fields : jet m (fun w => spacePart (d.graphNormal Y t w)) z +
      jet m (fun w => d.graphMetric Y t w - 1) z ≤ P * f.enlarged η j

theorem control (m : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields}
      {j : ℕ} {c z : SpatialVector} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
      {Y : ℝ × SpatialVector → SpatialVector},
      Buffered d H Y → t ∈ Icc 0 (width f j) → z ∈ O (3/8) →
      (∀ i ≤ m+2, C i ≤ L) → jet (m+2) (u d Y t) z ≤ K * f.enlarged η j →
      Control m d Y t z P := by
  obtain ⟨B,hB,hb⟩ := GraphJets.Model.composed m (by linarith : 1 ≤ K*2) hL hτ
  let D := max B K
  have hD : 1 ≤ D := hK.trans (le_max_right _ _)
  obtain ⟨N,hN,hn⟩ := Normal.difference m (by linarith : 1 ≤ D*2)
  let P := max (D*2 + ‖flat‖) (N*D)
  have hd : D ≤ P :=
    (le_mul_of_one_le_left (zero_le_one.trans hD) hN).trans (le_max_right _ _)
  refine ⟨P,hD.trans hd,?_⟩
  intro p η M H t f j c z C d Y h ht hz hc hu
  obtain ⟨ha,he,he'⟩ := GraphJets.sizes h
  have hg := hb h ht hz (fun i hi => hc i (by omega))
    (((mono (by omega : m ≤ m+2)).trans hu).trans (mul_le_mul_of_nonneg_left he' (zero_le_one.trans hK)))
  have hh := defect h ht hz (zero_le_one.trans hB) hg.1 hu
  have hv := hh.trans (mul_le_mul_of_nonneg_left he' (zero_le_one.trans hD))
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hd) (ha.trans he)),
    (state_bound h ht hz hv).trans (le_max_left _ _),hg.2.trans
      (mul_le_mul ((le_max_left _ _).trans hd) he ha (zero_le_one.trans (hD.trans hd))),?_⟩
  refine (add_le_add (Normal.spatial h ht hz m) le_rfl).trans
    ((hn h ht hz hv).trans ((mul_le_mul_of_nonneg_left hh (zero_le_one.trans hN)).trans ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (ha.trans he)

end Curvature.Exterior.GraphFields
