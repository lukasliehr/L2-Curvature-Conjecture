import Curvature.Harmonic.ComposeCutoff.Chain

/-!
# Smooth composition under mixed transition convergence

Part 3, `st:fd019-2:compose-cutoff`. We use uniform continuity at the
compact image of the limiting derivatives. This permits any globally
smooth outer map, independently of a common ball containing the images.
Each ordered classical derivative is the weak representative by
`LimitNotation.classicalArray_weak`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set X} {f : ℕ → X → E} {u : X → E} {φ : E → F}

/-- Smoothness near the closure may have a different neighbourhood
for every approximant. No nonemptiness hypothesis is needed. -/
theorem comp (h : Mixed O f u) (ho : IsOpen O) (hk : IsCompact (closure O))
    (hf : ∀ᶠ n in atTop, ∀ x ∈ closure O, ContDiffAt ℝ ∞ (f n) x)
    (hu : ∀ x ∈ closure O, ContDiffAt ℝ ∞ u x) (hφ : ContDiff ℝ ∞ φ) :
    Mixed O (fun n => φ ∘ f n) (φ ∘ u) := by
  have hs : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O := hf.mono fun _ hn x hx =>
    (hn x (subset_closure hx)).contDiffWithinAt
  have ht : ContDiffOn ℝ ∞ u O := fun x hx => (hu x (subset_closure hx)).contDiffWithinAt
  exact of_slots ho (hs.mono fun _ hn => hφ.comp_contDiffOn hn) (hφ.comp_contDiffOn ht)
    (fun _ => uniform_comp_slot h ho hk hs hu hφ)
    (fun _ => two_comp_slot h ho hk hs hu hφ)

/-- Form taking separate open neighbourhoods as explicit witnesses. -/
theorem comp_of_open (h : Mixed O f u) (ho : IsOpen O) (hk : IsCompact (closure O))
    (hf : ∀ᶠ n in atTop, ∃ U, IsOpen U ∧ closure O ⊆ U ∧ ContDiffOn ℝ ∞ (f n) U)
    {V : Set X} (hv : IsOpen V) (hs : closure O ⊆ V) (hu : ContDiffOn ℝ ∞ u V)
    (hφ : ContDiff ℝ ∞ φ) :
    Mixed O (fun n => φ ∘ f n) (φ ∘ u) := by
  refine h.comp ho hk ?_ (fun _ hx => hu.contDiffAt (hv.mem_nhds (hs hx))) hφ
  filter_upwards [hf] with n hn
  obtain ⟨U,hU,hsub,hc⟩ := hn
  exact fun _ hx => hc.contDiffAt (hU.mem_nhds (hsub hx))

end Curvature.Harmonic.Mixed
