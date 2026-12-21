import Curvature.Registration.SignedReference.Atoms
import Curvature.Cartan.Plancherel.Annuli

/-!
# The annular limit for the supplied profile

Item (4) of `st:fm188-1:signed-reference`. The spectral coefficient
and the joint profile are the original product-measurable choices.
At an integrable radial input the usual integral represents that
same real-line class.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Registration.UnitCoefficient

open Angular (Sphere Space σ)
open Atoms Atoms.Radial Cartan.Plancherel

variable {terminal : Bool} {n : ℕ} {R : UnitSlab terminal}
    {ph : Fin n → UnitPhase R} {G : UnitSources ph} (Q : UnitCoefficient G)

theorem profile_limit :
    ∀ᵐ γ ∂G.ν, ∀ᵐ θ ∂σ,
      let f := fun ξ => Q.f (γ,ξ)
      Q.profile.fibre (γ,θ) =ᵐ[volume] ⇑(line f θ) ∧
      (∀ j, ⇑(annular f θ j) =ᵐ[volume] (fun v =>
        ∫ r in band j, FourierScale.kernel r v * (r^3 • f (r • (θ : Space))))) ∧
      Tendsto (annular f θ) atTop (𝓝 (line f θ)) ∧
      (Integrable (fun r => raw f (θ,r)) →
        Q.profile.fibre (γ,θ) =ᵐ[volume] (fun v =>
          ∫ r in Ioi (0 : ℝ), FourierScale.kernel r v * (r^3 • f (r • (θ : Space))))) := by
  filter_upwards [Q.rep,Q.profile.section_ae] with γ hγ hQ
  have hm : Measurable (fun ξ => Q.f (γ,ξ)) := Q.measurable.comp measurable_prodMk_left
  filter_upwards [line_ae hm hγ,hQ] with θ hθ he
  rw [hθ.2.1] at he
  exact ⟨he,(line_truncation hθ.1).1,(line_truncation hθ.1).2,
    fun hi => he.trans (line_integral hi hθ.1).2⟩

end Curvature.Registration.UnitCoefficient
