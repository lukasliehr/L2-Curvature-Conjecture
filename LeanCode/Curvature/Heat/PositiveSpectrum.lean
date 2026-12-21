import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Positivity of the real spectrum

Part 5, `st:xb-024:positive-spectrum`. The first-linear quadratic
form in the text is written with the vector in mathlib's first slot.
-/

open Set
open scoped InnerProductSpace

namespace Curvature.Heat

theorem positive_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hs : IsSelfAdjoint T)
    (hp : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ ⟪x,T x⟫_ℂ = (r:ℂ)) :
    spectrum ℝ T ⊆ Ici 0 := by
  have ht : T.IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff_complex T).mpr
    intro x
    obtain ⟨r, hr, he⟩ := hp x
    have he' : ⟪T x,x⟫_ℂ = ⟪x,T x⟫_ℂ := hs.isSymmetric x x
    rw [he', he]
    exact ⟨rfl, hr⟩
  exact fun _ hx => SpectrumRestricts.nnreal_iff.mp ht.spectrumRestricts _ hx

end Curvature.Heat
