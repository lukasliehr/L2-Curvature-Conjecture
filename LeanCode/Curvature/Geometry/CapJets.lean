import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local extensions and ambient jets at a boundary

In the convention of `st:coarea:conventions` (C1), smoothness at a face is witnessed by
an extension to an open neighbourhood in the ambient model space. Agreement on the
given side determines every ambient derivative, including derivatives in directions
transverse to the face. The argument works with arbitrary normed vector targets, for
example spaces of multilinear maps.
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace Curvature

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `st:xb-001:smooth-local-composition` (Part 1). The extensions themselves compose
on a possibly smaller open neighbourhood. No interior assumption on the subtypes. -/
theorem smoothLocalComposition {A : Set E} {B : Set F} {C : Set G}
    (f : A → B) (g : B → C) (a : A) {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (ha : (a : E) ∈ U) (hfa : (f a : F) ∈ V)
    {f' : E → F} {g' : F → G} (hf : ContDiffOn ℝ ∞ f' U) (hg : ContDiffOn ℝ ∞ g' V)
    (hf' : ∀ x : A, (x : E) ∈ U → f' x = f x)
    (hg' : ∀ y : B, (y : F) ∈ V → g' y = g y) :
    ∃ W : Set E, IsOpen W ∧ (a : E) ∈ W ∧ ContDiffOn ℝ ∞ (g' ∘ f') W ∧
      ∀ x : A, (x : E) ∈ W → (g' ∘ f') x = g (f x) := by
  refine ⟨U ∩ f' ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hU hV,
    ⟨ha, show f' a ∈ V by rwa [hf' a ha]⟩,
    hg.comp (hf.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  intro x hx
  have hxV : f' x ∈ V := hx.2
  rw [Function.comp_apply, hf' x hx.1]
  exact hg' _ (by rwa [← hf' x hx.1])

/-- Two local representatives determine the same full ambient jet at a point of a
set of unique differentiability. The equality is between multilinear maps on `E`,
so the directions in all slots are unrestricted. -/
theorem ambientJet_eq {s : Set E} {p : E} {f g : E → F}
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (h : f =ᶠ[𝓝[s] p] g) (j : ℕ) :
    iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p := by
  have hj : (j : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le hj) hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le hj) hp]
  exact h.iteratedFDerivWithin_eq (h.eq_of_nhdsWithin hp) j

/-- Open extensions of a field may have different domains. All their ambient jets
agree on the entire overlap on the given side. -/
theorem ambientJets_eqOn {s U V : Set E} {f g : E → F} (hs : UniqueDiffOn ℝ s)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (h : EqOn f g (s ∩ (U ∩ V))) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) (s ∩ (U ∩ V)) := by
  intro p hp
  exact ambientJet_eq (hs.inter (hU.inter hV)) hp
    (hf.contDiffAt (hU.mem_nhds hp.2.1)) (hg.contDiffAt (hV.mem_nhds hp.2.2))
    (h.eventuallyEq.filter_mono inf_le_right) j

/-- `st:fm029-2:half-space` (1) (Part 5). In the Euclidean boundary chart the first
coordinate is indexed by `0`. Includes both boundary and interior points. -/
theorem halfSpaceJets_eqOn {d : ℕ} [NeZero d] {U V : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → F} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (h : EqOn f g ({x | 0 ≤ x 0} ∩ (U ∩ V))) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) ({x | 0 ≤ x 0} ∩ (U ∩ V)) := by
  have hs := (𝓡∂ d).uniqueDiffOn
  rw [range_modelWithCornersEuclideanHalfSpace] at hs
  exact ambientJets_eqOn hs hU hV hf hg h j

/-- A positive-width closed slab fixes both caps, in real time coordinates. There is
no claim of uniqueness from values on a singleton window. -/
theorem closedSlabJets_eqOn {a b : ℝ} (hab : a < b) {Ω : Set E} (hΩ : IsOpen Ω)
    {U V : Set (ℝ × E)} {f g : ℝ × E → F}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (h : EqOn f g ((Icc a b ×ˢ Ω) ∩ (U ∩ V))) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) ((Icc a b ×ˢ Ω) ∩ (U ∩ V)) :=
  ambientJets_eqOn ((uniqueDiffOn_Icc hab).prod hΩ.uniqueDiffOn) hU hV hf hg h j

/-- Why the singleton convention matters. Even a pair of globally smooth extensions
of the same values at one real time need not give the same ambient time derivative. -/
theorem singleton_jet_nonunique (t : ℝ) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ EqOn f g {t} ∧
      deriv f t ≠ deriv g t := by
  refine ⟨id, fun _ => t, contDiff_id, contDiff_const, ?_, ?_⟩
  · intro x hx
    exact hx
  · simp

end Curvature
