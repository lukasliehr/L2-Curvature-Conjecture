import Curvature.LowReference.TimeWindow.BulkTerms
import Curvature.LowReference.TimeWindow.FixedCaps
import Curvature.Strategy.NormalGraph.Distortion
import Curvature.Strategy.Reference.Bootstrap

/-!
# The tested quantities on all prefixes

Definitions of `st:low-reference:time-window:bootstrap`. The seven tried quantities are extended to
the time zero: the instantaneous slice terms keep their values at zero, and the integrated terms and
the scalar quantity vanish there. At positive times they are the quantities of
`st:low-reference:bootstrap`. The index set `J` adds the distortion `D` with the threshold `d`, and
`Y(s)` is the maximum over `J` of the suprema over `[0,s]` divided by the thresholds.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Extension.Classical (Choices Setup)
open Harmonic (X)
open Strategy (Phases ReferenceLabel ReferenceSlab Slab)
open Strategy.Label

universe u

local notation "S₃" => 𝓘(ℝ,X)

section Values

variable {S : Slab.{u}} (P : Phases S)

/-- The tried quantities `Φ_j(s)` for all `s ≥ 0`, `j ∈ J_try`, with `none` for the source norm. The
labels outside `J_try` have the value zero and are not used. -/
def trialValue (s : ℝ) : ReferenceLabel → ℝ≥0∞
  | some b1 => runningNorm (S.slice 2 (S.len S.R)) s
  | some b2 => flux P s
  | some b3 => runningNorm (S.slice 2 (S.len S.A)) s +
      runningNorm (S.slice 2 (S.len (S.full S.A))) s
  | some b4 => runningNorm (S.slice 4 (S.len S.A₀)) s +
      runningNorm (S.slice 2 (S.len (S.grad S.A₀))) s + S.mixed (Ioo 0 s) 2 ⊤ (S.len S.A₀) +
      runningNorm (S.slice 3 (S.len (S.grad S.A₀))) s +
      runningNorm (S.slice (3 / 2) (S.len (S.grad (S.grad S.A₀)))) s +
      S.mixed (Ioo 0 s) 2 (42 / 13) (S.len (S.time S.A₀)) +
      S.mixed (Ioo 0 s) 2 (14 / 9) (S.len (S.grad (S.time S.A₀)))
  | some b8' => scalar P s
  | some b11 => S.mixed (Ioo 0 s) 2 7 (S.len S.A)
  | none => sourceTerm S s
  | _ => 0

theorem mixed_zero (p q : ℝ≥0∞) (f : S.M → ℝ) : S.mixed (Ioo 0 0) p q f = 0 := by
  rw [Slab.mixed,Ioo_self,Measure.restrict_empty,eLpNorm_measure_zero]

/-- At zero the instantaneous slice terms remain, and all other quantities vanish. -/
theorem trialValue_zero : trialValue P 0 (some b1) = S.slice 2 (S.len S.R) 0 ∧
    trialValue P 0 (some b2) = 0 ∧
    trialValue P 0 (some b3) = S.slice 2 (S.len S.A) 0 + S.slice 2 (S.len (S.full S.A)) 0 ∧
    trialValue P 0 (some b4) = S.slice 4 (S.len S.A₀) 0 + S.slice 2 (S.len (S.grad S.A₀)) 0 +
      S.slice 3 (S.len (S.grad S.A₀)) 0 + S.slice (3 / 2) (S.len (S.grad (S.grad S.A₀))) 0 ∧
    trialValue P 0 (some b8') = 0 ∧ trialValue P 0 (some b11) = 0 ∧ trialValue P 0 none = 0 := by
  refine ⟨runningNorm_zero _,flux_zero P,?_,?_,scalar_zero P,mixed_zero _ _ _,sourceTerm_zero⟩
  · simp only [trialValue,runningNorm_zero]
  · simp only [trialValue,runningNorm_zero,mixed_zero,add_zero]

variable {c : Choices} {U : Setup c} {C_I ε : ℝ} (R : ReferenceSlab.{u} U C_I ε)

/-- At positive times the values are the quantities of the reference bootstrap on the prefix. -/
theorem trialValue_eq {s : ℝ} (h₀ : 0 < s) (hs : s ≤ R.S.τ) {j : ReferenceLabel}
    (hj : j ∈ ReferenceLabel.trial) : trialValue R.phases s j = R.Φ h₀ hs j := by
  simp only [ReferenceLabel.trial,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (runningNorm_pos _ h₀).trans (R.S.Φ_b1 _ h₀ hs).symm
  · exact flux_eq h₀ hs R.phases
  · refine Eq.trans ?_ (R.S.Φ_b3 _ h₀ hs).symm
    simp only [trialValue,runningNorm_pos _ h₀]
    rfl
  · refine Eq.trans ?_ (R.S.Φ_b4 _ h₀ hs).symm
    simp only [trialValue,runningNorm_pos _ h₀]
    rfl
  · exact scalar_eq R.phases h₀ hs
  · exact (R.S.Φ_b11 _ h₀ hs).symm
  · exact dif_pos ⟨h₀,hs⟩

end Values

section Tests

/-- The indices `J = J_try ∪ {D}`, with `none` for `D`. -/
def windowTests : Finset (Option ReferenceLabel) := insert none (ReferenceLabel.trial.map .some)

/-- The thresholds `b_j`, with `b_D = d`. -/
def windowBound (M ε d : ℝ) : Option ReferenceLabel → ℝ
  | none => d
  | some j => ReferenceLabel.bound M ε j

theorem windowBound_pos {M ε d : ℝ} (hM : 0 < M) (hε : 0 < ε) (hd : 0 < d) :
    ∀ j, 0 < windowBound M ε d j
  | none => hd
  | some j => ReferenceLabel.bound_pos hM hε j

/-- In particular `b_{8^ref} = M²ε`. -/
theorem windowBound_scalar (M ε d : ℝ) : windowBound M ε d (some (some b8')) = M ^ 2 * ε := rfl

theorem card_windowTests : windowTests.card = 8 := by decide

theorem windowTests_nonempty : windowTests.Nonempty := ⟨none,Finset.mem_insert_self _ _⟩

variable {S : Slab.{u}} (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) (P : Phases S)

/-- The quantities `Φ_j(s)`, `j ∈ J`, with `Φ_D(s) = D(s) = sup_x ∫₀ˢ n|k|_{g(t)}(t,x) dt` for fixed
normal labels `x`. -/
def windowValue (j : Option ReferenceLabel) (s : ℝ) : ℝ≥0∞ :=
  match j with
  | none => LeafHessian.distortion (S.coords_product Ψ) s
  | some j => trialValue P s j

/-- The function `Y(s) = max_{j ∈ J} sup_{0 ≤ r ≤ s} Φ_j(r) / b_j`. -/
def prefixSize (M ε d s : ℝ) : ℝ :=
  windowTests.sup' windowTests_nonempty fun j =>
    (⨆ r ∈ Icc 0 s, windowValue Ψ P j r).toReal / windowBound M ε d j

end Tests

end Curvature.LowReference.TimeWindow
