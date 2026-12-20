import Curvature.Weighted.Ordered
import Curvature.Measure.Mollifier.Classical
import Curvature.Einstein.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth data on the closed unit ball

Definition 24.2 (`st:extension:notation`). We use total representatives
with equality on the closed ball. The Sobolev norm is the existing
unweighted multi-index norm on the restricted volume measure.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

abbrev X := Curvature.Weighted.X
abbrev Values (q : ℕ) := EuclideanSpace ℝ (Fin q)

def direction (x : X) : X := ‖x‖⁻¹ • x

def radial (θ : X) (t : ℝ) : X := (1 + t) • θ

theorem norm_direction {x : X} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem radial_direction {x : X} (hx : x ≠ 0) : radial (direction x) (‖x‖ - 1) = x := by
  rw [radial, direction, show 1 + (‖x‖ - 1) = ‖x‖ by ring, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

theorem smooth_direction {x : X} (hx : x ≠ 0) : ContDiffAt ℝ ∞ direction x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem radial_norm {θ : X} (hθ : ‖θ‖ = 1) {t : ℝ} (ht : -1 ≤ t) :
    ‖radial θ t‖ = 1 + t := by
  rw [radial, norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

/-- A restriction of a smooth map defined on an open neighbourhood.
Values of `f` off the closed ball play no role. -/
def SmoothData (f : X → E) : Prop :=
  ∃ (U : Set X) (g : X → E), IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
    EqOn f g (closedBall 0 1)

/-- The reference function can be taken smooth and compactly supported
on the entire space. The reflection operator will depend only on `f`. -/
theorem SmoothData.global (hf : SmoothData f) :
    ∃ g : X → E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn f g (closedBall 0 1) := by
  obtain ⟨U, g, ho, hs, hg, he⟩ := hf
  obtain ⟨χ, hc, _, hone, hk, hsupp, _⟩ := Einstein.compact_cutoff
    (isCompact_closedBall (0 : X) 1) ho hs
  refine ⟨χ • g, contDiff_iff_contDiffAt.mpr fun x => ?_, hk.smul_right, ?_⟩
  · by_cases hx : x ∈ U
    · exact hc.contDiffAt.smul (hg.contDiffAt (ho.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.mem_nhds
        (show x ∉ tsupport χ from fun h => hx (hsupp h))] with y hy
      exact show χ y • g y = 0 by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · intro x hx
    change f x = χ x • g x
    rw [hone.self_of_nhdsSet x hx, one_smul, he hx]

theorem SmoothData.collar (hf : SmoothData f) {δ : ℝ} (hd : 0 < δ) :
    ∃ (ε : ℝ) (g : X → E), 0 < ε ∧ ε < δ ∧ ContDiffOn ℝ ∞ g (ball 0 (1 + ε)) ∧
      EqOn f g (closedBall 0 1) := by
  obtain ⟨g, hg, _, he⟩ := hf.global
  exact ⟨δ/2, g, half_pos hd, half_lt_self hd, hg.contDiffOn, he⟩

theorem SmoothData.interior (hf : SmoothData f) : ContDiffOn ℝ ∞ f (ball 0 1) := by
  obtain ⟨g, hg, _, he⟩ := hf.global
  exact hg.contDiffOn.congr fun _ hx => he (ball_subset_closedBall hx)

abbrev Hm (Ω : Weighted.Region) (m : ℕ) (f : X → E) := Weighted.MemSobolev Ω m f
abbrev HmNorm (Ω : Weighted.Region) (m : ℕ) (f : X → E) := Weighted.unweightedNorm Ω m f

theorem classical_partial [CompleteSpace E] {Ω : Weighted.Region}
    (hf : ContDiffOn ℝ ∞ f (Ω : Set X)) (α : Weighted.Index) :
    Weighted.derivative Ω α f =ᵐ[Weighted.vol Ω]
      Sobolev.directional (Sobolev.coordinateDirections α) f :=
  Weighted.derivative_unique (Sobolev.hasWeakPartial_of_contDiffOn hf α)

end Curvature.Extension.Ball
