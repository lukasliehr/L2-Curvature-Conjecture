import Curvature.Weighted.WeakCalculus.Integration
import Curvature.Weighted.Spaces
import Curvature.Analysis.MixedProduct.Open

/-!
# Classical partials in weak identities

Lemma 5.7 (`st:fm005-1:classical-weak`), including the derivative of
order zero. All weak identities use real tests even for a complex
Euclidean target, using its underlying real vector space.
-/

open Filter MeasureTheory TopologicalSpace Set
open scoped ContDiff Distributions

noncomputable section

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens V} {f : V → E} {m : ℕ} {μ : Measure V} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] in
theorem memLp_two_of_continuousOn {U : Set V} (hf : ContinuousOn f U)
    {K : Set V} (hk : K ⊆ U) (hK : IsCompact K) : MemLp f 2 (μ.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono hk).aestronglyMeasurable hK.measurableSet)).mpr
      (((hf.mono hk).norm.pow 2).integrableOn_compact hK)

theorem directional_weak (hf : ContDiffOn ℝ m f Ω)
    {vs : List V} (hn : vs.length ≤ m) : HasWeakDeriv μ Ω vs f (directional vs f) := by
  induction vs with
  | nil =>
    exact HasWeakDeriv.refl (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  | cons v vs ih =>
    have hc : ContDiffOn ℝ 1 (directional vs f) Ω := by
      simpa using directional_contDiffOn (k := 1) (vs := vs) Ω.isOpen hf
        (by simp only [List.length_cons] at hn; omega)
    have h := (ih ((Nat.le_succ _).trans hn)).append (hasWeakDeriv_of_contDiffOn hc v)
    exact h.perm List.perm_append_comm

/-- All iterated partials up to the available order are both locally
square-integrable and the corresponding weak derivatives. -/
theorem classical_weak {d : ℕ} {U : Opens (Domain d)} {u : Domain d → E}
    (hu : ContDiffOn ℝ m u U) (α : MultiIndex d) (hα : (∑ i, α i) ≤ m) :
    HasWeakPartial U α u (directional (coordinateDirections α) u) ∧
    ∀ K ⊆ (U : Set (Domain d)), IsCompact K →
      MemLp (directional (coordinateDirections α) u) 2 (volume.restrict K) := by
  have hn : (coordinateDirections α).length ≤ m := by simpa
  have hc := (directional_contDiffOn (k := 0) U.isOpen hu
    (show 0 + (coordinateDirections α).length ≤ m by simpa using hn)).continuousOn
  exact ⟨directional_weak hu hn, fun _ hk hK => memLp_two_of_continuousOn hc hk hK⟩

end Curvature.Sobolev

namespace Curvature.Weighted

open Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {s : ℕ}

theorem classical_localSobolev (hf : ContDiffOn ℝ s f Ω) : LocalSobolev Ω s f where
  localL2 := fun _ h hK => memLp_two_of_continuousOn hf.continuousOn h hK
  exists_deriv α := by
    obtain ⟨hd, hloc⟩ := classical_weak hf α.val (mem_indices.mp α.property)
    exact ⟨_, hloc, hd⟩

theorem derivative_classical [CompleteSpace E] (hf : ContDiffOn ℝ s f Ω)
    {α : Index} (hα : degree α ≤ s) :
    derivative Ω α f =ᵐ[vol Ω] Mixed.derivs axis α f := by
  rw [Mixed.derivs_axis]
  exact derivative_unique (classical_weak hf α hα).1

end Curvature.Weighted
