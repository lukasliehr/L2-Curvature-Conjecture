import Curvature.Terminal.Entry.Tails

/-!
# The coefficient data for crossing on every shorter interval

For Lemma `st:a20-reference-buffer:coefficients`. A smooth admissible development whose leaves have
a bounded second form and bounded intrinsic sizes of every order on `[0,b)` has coefficient data for
crossing, in the initial coordinates, on `[0,a]` for every `a < b`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Terminal.Entry

open Harmonic (X)
open LowReference (CrossingCoefficients crossing_relabel induced_refl)
open Restart.GraphSlab (lengthSup)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {D : MaximalData.{u}} {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) {a b κ : ℝ} {A : ℕ → ℝ}

/-- The leaves as maximal data do not depend on the labels. -/
theorem relabel_datum (s : J) : (C.development d).datum s = d.datum s := rfl

/-- The leaf fields in the coordinates x are those of the development with the labels `ℝ³`. -/
theorem relabel_fields (s : J) :
    (C.development d).product.metric s = LowReference.chartMetric d C.x s ∧
      (C.development d).product.second (C.development d).space s =
        LowReference.chartSecond d C.x s := by
  obtain ⟨h₁,h₂,-⟩ := LowReference.chart_fields (C.development d) (Diffeomorph.refl S₃ X ∞) s
  obtain ⟨h₃,h₄,-⟩ := LowReference.chart_fields d C.x s
  exact ⟨(induced_refl _).symm.trans (h₁.trans h₃.symm),
    (induced_refl _).symm.trans (h₂.trans h₄.symm)⟩

/-- The leaf fields in the coordinates x are jointly smooth up to the ends of the time interval. -/
theorem chart_joint (hd : d.Smooth) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => components (LowReference.chartMetric d C.x z.1) z.2)
      (J.carrier ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => components (LowReference.chartSecond d C.x z.1) z.2)
      (J.carrier ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => LowReference.chartLapse I h t F C.x z.1 z.2)
      (J.carrier ×ˢ univ) := by
  obtain ⟨h₁,h₂,h₃⟩ := joint_arrays (C.development d) hd
  exact ⟨h₁.congr fun z hz => congrArg (fun g => components g z.2)
      (relabel_fields C d ⟨z.1,hz.1⟩).1.symm,
    h₂.congr fun z hz => congrArg (fun g => components g z.2)
      (relabel_fields C d ⟨z.1,hz.1⟩).2.symm,h₃⟩

/-- **The coefficient data for crossing on `[0,a]`**, with the comparison constant `Λ₀ e^{2bκ}`. -/
theorem crossing_exists (hd : d.Smooth) (hm : d.Admissible) (hJ : Ico 0 b ⊆ J.carrier)
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → lengthSup (d.datum s) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.datum s).P j ≤ ENNReal.ofReal (A j))
    (ha : 0 < a) (hab : a < b) :
    ∃ ν : ℝ, CrossingCoefficients d C.x 0 a (Λ₀ * Real.exp (2*b*κ)) ν := by
  let d' := C.development d
  have hF := flow d' C.bounds hd hJ hκ hk hA hp ha hab
  have hi : Icc 0 a ⊆ J.carrier := fun s hs => hJ ⟨hs.1,hs.2.trans_lt hab⟩
  have hc : Continuous fun y => components C.g y - 1 := by
    have h₀ := hF.slice_metric (left_mem_Icc.mpr ha.le)
    rw [d'.initial_metric] at h₀
    exact h₀.continuous.sub continuous_const
  obtain ⟨ν,hν⟩ := flow_coefficients hF (fun ε hε => by
      rw [d'.initial_metric]
      exact weighted_tail (by norm_num) C.bounds.metric_weighted hc hε)
    (fun s hs => (label_lapse d' (C.space.initialCoordinates C.bounds).endData hd hJ hκ hA hk hp ha
      hab ⟨s,hi hs⟩ hs.2).2)
  exact ⟨ν,(crossing_relabel C d).mp {
    toCoefficientBounds := hν.congr (fun s _ => induced_refl _) (fun s _ => rfl)
      (fun s _ => induced_refl _)
    smooth := hd
    admissible := hm
    lt := ha
    subset := hi }⟩

end Curvature.Terminal.Entry
