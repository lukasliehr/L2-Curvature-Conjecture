import Curvature.Aggregation.PrefixDomain.Choices
import Curvature.Aggregation.PrefixHeat.Exterior

/-!
# The faces of the signed preparation domain

Lemma `st:fd147-3:domain`, field (2). The exterior lemma of the full parameters gives a constant
`K₀` after the choices of `D₀`. For every `K_e ≥ K₀` and all witnesses `η_ext,C_E` at
`(K_e,R₀,R₁,B_q)`, sufficiently small data have one dyadic sequence with the exterior bounds on
every signed prefix of the product. The face input at `K` is the one of the individual estimates.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Initial.Annulus (Parameters)
open Optical.NormalData (Sign)
open PrefixData (FullChoices exists_exterior)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Field (2) of the signed preparation domain.** The number `K₀` follows the full parameters. For
all numbers with `K_e ≥ K₀` and all sufficiently small data, every signed prefix of the datum with
the face input at `K` and the affine radius `3/2` satisfies the face field of the prepared choices.
The size is at most `η_ext`. -/
theorem exists_faces (G : FullChoices.{u} p) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ N : DomainNumbers G, K₀ ≤ N.Ke → G.toDomainChoices.Small.{u} fun X D => ∀ (σ : Sign)
      (Z : SignedPrefix N.optical.toPrefixChoices X.S X.record.q.η),
      X.IsSigned D.labels.toLabelCharts G.comparisons.spec.1.2.2.2.2.1 G.cap.system σ Z →
        Z.FaceInput G.comparisons.K (3/2) → FaceField N.optical.toOpticalChoices Z := by
  obtain ⟨-,K₀,h₁,-,h⟩ := exists_exterior.{u} G.toDomainChoices
  refine ⟨K₀,h₁,fun N hN => ?_⟩
  obtain ⟨η₀,h₀,h₂⟩ := (h N.Ke hN N.Bq N.one_le_Bq N.cutoff).2 N.ηext N.CE N.exterior
  refine ⟨η₀,h₀,fun X D hX σ Z hZ hF => ?_⟩
  have H := h₂ X D hX
  obtain ⟨E,-,hE⟩ := H.field
  exact ⟨hF,⟨E,hE rfl Z hZ.datum⟩,H.small.2.trans (min_le_right _ _)⟩

end Curvature.Aggregation.PrefixDomain
