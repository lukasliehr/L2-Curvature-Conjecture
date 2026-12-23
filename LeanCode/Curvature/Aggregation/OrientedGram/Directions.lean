import Curvature.Aggregation.OrientedGram.SignedTest

/-!
# Borel directions and supported representatives

Lemma `st:ff136-1:directions`. The set `A_Ω` of frequencies with direction in a macrocap is Borel,
and every class supported there has a Borel representative that is zero off `A_Ω`. For every such
representative `h` and every centre `ν` the function `g_ν(ξ) = η_ν(ξ/|ξ|)|h(ξ)|²` with `g_ν(0) = 0`
is Borel and `0 ≤ g_ν ≤ |h|²`. It is the mass density of `h`, since `h(0) = 0`.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit unit_apply)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {κ : ProductConstants}

/-- Every prefix with a spectral class extends to a test, and `A_Ω` is Borel. -/
theorem PrefixClass.exists_test (d : PrefixClass C κ) :
    MeasurableSet d.support ∧ ∃ t : SignedTest C κ, t.toPrefixClass = d := by
  obtain ⟨h,hh⟩ := Spectral.exists_representative (d.system.cell_measurable d.k) d.h₀
  exact ⟨d.system.cell_measurable d.k,⟨d,h,hh⟩,rfl⟩

namespace SignedTest

variable (t : SignedTest C κ)

open Classical in
/-- `g_ν(ξ) = η_ν(ξ/|ξ|)|h(ξ)|²` for `ξ ≠ 0` and `g_ν(0) = 0`. -/
def massWeight (ν : Sphere) (ξ : Space) : ℝ :=
  if hξ : ξ = 0 then 0 else t.weight ν ⟨‖ξ‖⁻¹ • ξ,unit_apply hξ ▸ (unit ξ).2⟩ * ‖t.h ξ‖ ^ 2

/-- A representative vanishes at the origin, so `g_ν` is the mass density `η_ν|h|²`. -/
theorem massWeight_eq (ν : Sphere) :
    t.h 0 = 0 ∧ t.massWeight ν = t.system.massDensity t.h ν := by
  have h₀ : t.h 0 = 0 := (t.represents.datum.mono (t.system.cell_subset _)).origin
    CapSystem.annulus_two
  refine ⟨h₀,funext fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · rw [massWeight,dif_pos hξ,CapSystem.massDensity,hξ,h₀,norm_zero]
    ring
  · rw [massWeight,dif_neg hξ,CapSystem.massDensity]
    exact congrArg (fun θ => t.system.η ν θ * ‖t.h ξ‖ ^ 2) (Subtype.ext (unit_apply hξ).symm)

/-- **Lemma** `st:ff136-1:directions` for one test. -/
theorem massWeight_spec {ν : Sphere} (hν : ν ∈ t.system.Γ) :
    Measurable (t.massWeight ν) ∧
      ∀ ξ, 0 ≤ t.massWeight ν ξ ∧ t.massWeight ν ξ ≤ ‖t.h ξ‖ ^ 2 := by
  rw [(t.massWeight_eq ν).2]
  refine ⟨((t.system.borel ν hν).comp Initial.Differentiate.unit_measurable).mul
    (t.represents.borel.norm.pow_const 2),fun ξ => ⟨mul_nonneg (t.system.mem ν hν _).1
      (sq_nonneg _),mul_le_of_le_one_left (sq_nonneg _) (t.system.mem ν hν _).2⟩⟩

end SignedTest

end Curvature.Aggregation
