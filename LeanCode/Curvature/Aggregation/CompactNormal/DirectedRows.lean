import Curvature.Aggregation.CoefficientBounds.Coefficient
import Curvature.Aggregation.CompactNormal.Result
import Curvature.Aggregation.OrientedGram.CompactRemainder

/-!
# The coefficient and normal rows of a prepared pair

Lemma `st:fd144-2:directed-compact`. The records of a prepared pair are the data of Proposition
`st:a17-b2-geometry:coefficient` and of Lemma `st:fm144-3:compact-normal` with `v = h₀`, `θ₀ = θ`
and the volume `dV`. The lapse row of the product field bounds the own `L²` norm of
`∇_P(d_P log b)` by `K_f η`. Hence `C₂` is at most `C E 𝓡_j(r)`, and `D₁` is at most
`C E (Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹ + Λ⁻¹ + Λ^(-1/2) r⁻²)`, in both orders of the centres.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open CapInputs (NormalPair)
open CompactNormal (normalCost)
open PreparedPair (coefficientSymbol normalSymbol)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

namespace PairDatum

variable (d : PairDatum C κ)

/-- The bound `Λ^(-1/12) r⁻² + Λ^(-1/2) r⁻¹ + Λ⁻¹ + Λ^(-1/2) r⁻²` of the normal row. -/
def normalKernel : ℝ :=
  d.Λ ^ (-1/12 : ℝ) * d.r ^ (-2:ℤ) + d.Λ ^ (-1/2 : ℝ) * d.r ^ (-1:ℤ) + d.Λ⁻¹ +
    d.Λ ^ (-1/2 : ℝ) * d.r ^ (-2:ℤ)

/-- The lapse row of the product field on the caps of the pair,
`‖∇_P(d_P log b)‖_{own,2} ≤ K_f η`. -/
theorem slope_caps (m : Fin 2) : d.X.charted.own (d.record.B m) 2
    (fun q θ => PrefixData.slopeScreen d.phase θ q) ≤ ENNReal.ofReal (κ.Kf * d.η) := by
  refine le_trans (iSup₂_le fun θ _ => ?_) ((le_add_self.trans
    (le_self_add.trans le_self_add)).trans d.field.slopes)
  exact le_iSup₂_of_le (f := fun θ (_ : θ ∈ (univ : Set Angular.Sphere)) =>
    ⨆ v, eLpNorm (fun q => PrefixData.slopeScreen d.phase θ q) 2 (d.X.charted.face v θ))
      θ (mem_univ θ) le_rfl

/-- The two rows in the order of the datum are the pairings of its records. -/
theorem directed_pairings : d.C₂ d.f d.f = d.record.pairing d.X.charted.dV
      (GeometricRows.inputSymbol d.phase d.record.symbol.f d.record.symbol.f) ∧
    d.D₁ d.f d.f = d.record.pairing d.X.charted.dV
      (normalSymbol d.phase d.record.symbol.f d.record.symbol.f) := ⟨rfl,rfl⟩

end PairDatum

/-- **Lemma** `st:fd144-2:directed-compact`. The constant is fixed after the choices of the prefix
and the numerical bounds, before the datum. In either order of the centres the integrals `C₂` and
`D₁` with the full inputs `(f,f')` converge absolutely and satisfy the two bounds. -/
theorem directed_compact (C : PrefixChoices p) (κ : ProductConstants) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ d₀ : PairDatum C κ, ∀ d ∈ ({d₀,d₀.swap} : Set (PairDatum C κ)),
      d.ConvergentRow (coefficientSymbol d.phase d.f d.f) ∧
      d.ConvergentRow (normalSymbol d.phase d.f d.f) ∧
      ‖d.C₂ d.f d.f‖ ≤ K * d₀.E * commonKernel d₀.pair.j d₀.r ∧
      ‖d.D₁ d.f d.f‖ ≤ K * d₀.E * d₀.normalKernel := by
  obtain ⟨C₁,h₁,H₁⟩ :=
    CapInputs.compact_coefficient κ.toNormalConstants.toGeometryConstants C.K κ.Kf
  obtain ⟨C₂,h₂,H₂⟩ := CompactNormal.compact_normal κ.toNormalConstants C.K
  refine ⟨C₁ + C₂,add_nonneg h₁ h₂,fun d₀ d hd => ?_⟩
  have key (d : PairDatum C κ) : ‖d.C₂ d.f d.f‖ ≤ (C₁ + C₂) * d.E * commonKernel d.pair.j d.r ∧
      ‖d.D₁ d.f d.f‖ ≤ (C₁ + C₂) * d.E * d.normalKernel := by
    obtain ⟨-,-,eΛ,-,er,-,eE,-⟩ := d.record_eq
    have hE := d.sizes.2.2.2.2
    have hr : 1 ≤ d.r := by
      obtain ⟨-,-,-,-,-,-,-,r₁,r₂,-,-⟩ := d.spec
      exact r₁.trans r₂
    have k₁ := (commonKernel_pos d.pair.j hr).le
    have hn : normalCost d.record.toScalarPair = d.normalKernel := by
      rw [normalCost,eΛ,er,PairDatum.normalKernel]
    have k₂ : 0 ≤ d.normalKernel := hn ▸ (CompactNormal.cost_parts d.record.toScalarPair).1
    constructor
    · have h := (H₁ d.record.toGeometryPair d.slope_caps).1.2
      rw [er,eE] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h₂) hE) k₁)
    · have h := (H₂ d.record d.record (.inl rfl)).2.2.2
      rw [hn,eE,← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left h₁) hE) k₂)
  have conv (d : PairDatum C κ) : d.ConvergentRow (coefficientSymbol d.phase d.f d.f) ∧
      d.ConvergentRow (normalSymbol d.phase d.f d.f) :=
    ⟨d.compact_remainder.1.convergent.2.2.2.2.2,d.compact_remainder.1.convergent.2.2.2.2.1⟩
  refine ⟨(conv d).1,(conv d).2,?_⟩
  rcases hd with rfl | h
  · exact key _
  · obtain rfl := mem_singleton_iff.mp h
    obtain ⟨-,⟨eΛ,-,er,-,eE⟩,-⟩ := d₀.swap_eq
    have h := key d₀.swap
    have en : d₀.swap.normalKernel = d₀.normalKernel := by
      rw [PairDatum.normalKernel,eΛ,er,PairDatum.normalKernel]
    rw [en,eE,er] at h
    exact h

end Curvature.Aggregation
