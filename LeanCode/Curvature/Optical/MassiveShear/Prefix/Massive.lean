import Curvature.Optical.MassiveShear.Comparison
import Curvature.Optical.MassiveShear.Prefix.Statement

/-!
# Localized massive data on the prepared product

`st:fd115-2:massive`. Every angular prefix within the tests of the sharp estimate and the new
thresholds supplies the prepared family and its localization on its own slab, with the graph charts
of the sharp prefix and the slab, phase, frame, optical charts and cutoff of the buffer. The
estimates of the localized split are those of `st:a19-shear-sector:comparison` with the parameters
`(2,Λ_g,2√2,I₀,C_e,R_*,φ)`. They give the localized shear estimates of every record formed from this
buffer, with a constant chosen before the slab, the sizes and the prefix.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open Bootstrap.SharpEstimate (Conclusion)
open Buffer (AngularChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The estimates of the split of a localized family for fixed parameters. -/
theorem split_bounds {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) (φ : Buffer.Step)
    (Λ A₀ I₀ C R Cₑ : ℝ) : ∃ C₁ C₂ : ℝ, ∀ {S h η : ℝ}
      (L : Localized T prof φ S h η Λ A₀ I₀ C R Cₑ), SplitBounds L C₁ C₂ := by
  obtain ⟨Cq,-,H⟩ := localized_comparison T prof
  obtain ⟨CR,-,H⟩ := H φ Λ A₀ I₀ C R Cₑ
  let B := Buffer.BufferSlab.phaseConst A₀ Λ I₀ (3*R)
  refine ⟨CR,max (Cq A₀ B 4) (Cq A₀ B 6),fun {S h η} L => ?_⟩
  obtain ⟨-,-,H⟩ := H L
  obtain ⟨h₁,h₂,h₃⟩ := H 0 S le_rfl L.pos.le le_rfl
  refine ⟨h₁,h₂,fun q hq α σ => (h₃ q hq α σ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ L.size.1) (norm_nonneg _)
  rcases hq with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- `st:fd115-2:massive`. The thresholds `h_s`, `η_s` are those of the sharp estimate at `K_s` for
the preparation, which is the hypothesis `Hs`. -/
theorem localized_massive (P : AngularChoices p₀) {hs ηs B : ℝ}
    (Hs : Conclusion P.cutoff P.profiles P.Ks hs ηs B) :
    ∃ (K Cₑ hm ηm C : ℝ) (T : Thresholds K), LocalizedMassive P hs ηs T Cₑ hm ηm C :=
  localizedMassive_of_split P Hs fun T _ _ => split_bounds T _ _ _ _ _ _ _ _

end Curvature.Optical.MassiveShear.Prefix
