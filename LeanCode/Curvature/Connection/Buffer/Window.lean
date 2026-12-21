import Curvature.Analysis.TimeDerivative
import Curvature.Elliptic.Conventions.Spaces
import Curvature.Analysis.MixedProduct.Open
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Gauge and time conventions on the closed window

Definition 39.6 and the general time composition rule of Lemma 39.7.
A singleton uses constant extension. In particular it imposes no
equation on a chosen extension of a time-indexed family.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Buffer

abbrev Gauge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := Elliptic.H1 ℝ E

theorem gauge_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : Gauge E) :
    ‖u‖ = ‖u.value‖ + ‖u.gradient‖ := Elliptic.H1.norm_eq u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {k : ℕ∞} {y : ℝ → E}

def Path (a b : ℝ) (k : ℕ∞) (y : ℝ → E) : Prop :=
  if a = b then ContDiff ℝ k (fun _ : ℝ => y a) else ContDiffOn ℝ k y (Icc a b)

theorem path_iff (hab : a < b) :
    Path a b k y ↔ ∃ u, Time.IsJet (Icc a b) k y u := by
  rw [Path,if_neg hab.ne,Time.contDiffOn_iff_jet (uniqueDiffOn_Icc hab)]

theorem path_singleton (a : ℝ) (k : ℕ∞) (y : ℝ → E) : Path a a k y := by
  rw [Path,if_pos rfl]
  exact contDiff_const

theorem Path.comp {U : Set E} {H : E → F} (hy : Path a b k y)
    (hH : ContDiffOn ℝ ∞ H U) (hu : MapsTo y (Icc a b) U) :
    Path a b k (H ∘ y) := by
  by_cases hab : a = b
  · subst b
    exact path_singleton _ _ _
  rw [Path,if_neg hab] at hy ⊢
  exact (hH.of_le (WithTop.coe_le_coe.mpr (le_top : k ≤ ⊤))).comp hy hu

def coordinate : Fin 4 → ℝ × Sobolev.Domain 3 :=
  Fin.cons (α := fun _ => ℝ × Sobolev.Domain 3) (1,0) (fun i => (0,Sobolev.axis i))

/-- The extension of the degree-zero jet agrees with the prescribed
values even on the two faces. All other jets are taken in the interior. -/
def JointSmooth (a b : ℝ) (f : ℝ × Sobolev.Domain 3 → E) : Prop :=
  if a = b then ContDiff ℝ ∞ (fun z : ℝ × Sobolev.Domain 3 => f (a,z.2)) else
  ContinuousOn f (Icc a b ×ˢ univ) ∧ ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ) ∧
  ∀ α : Sobolev.MultiIndex 4, ∃ d : ℝ × Sobolev.Domain 3 → E,
    ContinuousOn d (Icc a b ×ˢ univ) ∧ EqOn d (Mixed.derivs coordinate α f) (Ioo a b ×ˢ univ)

end Curvature.Connection.Buffer
