import Curvature.Measure.Coarea.Polar
import Curvature.Measure.Representative
import Curvature.Strichartz.Parametrix.Phase
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Phase pairs and spectral classes

Definition `st:parametrix:half-wave`. A phase pair on the slab over `[s,t₁]` consists of one
smooth function of the point and the angle for each sign, with `|∇u_σ| > 0` and
`T u_σ = -σ |∇u_σ|`. A coefficient pair is a class of Borel functions `ℝ³ → ℂ²` modulo equality
almost everywhere, which is the same for the completed Lebesgue measure.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strichartz

open Coarea (sliceGradient)
open Sobolev (Domain)
open Angular (Sphere σ)

/-- The two signs. -/
abbrev Branch := {σ : ℝ // σ = -1 ∨ σ = 1}

section Pair

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}

/-- A phase pair on a slab. The slab over the interval `[s,t₁]` gives the pairs with birth
time `s`. -/
structure PhasePair (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (u : Branch → M × Sphere → ℝ) : Prop where
  smooth : ∀ σ, SmoothScalar (I.prod (𝓡 2)) (u σ)
  positive : ∀ σ p θ, 0 < Coarea.slope I g t (fun q => u σ (q,θ)) p
  signed : ∀ σ p θ, mvfderiv I (fun q => u σ (q,θ)) p (normal I g t p) =
    -σ.val * Coarea.slope I g t (fun q => u σ (q,θ)) p

namespace PhasePair

variable {u : Branch → M × Sphere → ℝ} (h : Coarea.TemporalSlab (V := V) I g J t P j)
include h

/-- Each component of a pair is a phase of its sign. -/
theorem component (U : PhasePair I g t u) (σ : Branch) : Phase I g t σ.val (u σ) :=
  Phase.of_equation h (U.smooth σ) σ.property (U.positive σ) (U.signed σ)

/-- Equivalently the slice gradients do not vanish and the eikonal and signed equations hold. -/
theorem of_phases (U : ∀ σ : Branch, Phase I g t σ.val (u σ)) : PhasePair I g t u :=
  ⟨fun σ => (U σ).smooth,fun σ => (U σ).positive,fun σ => (U σ).equation h⟩

end PhasePair

namespace Phase

variable {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u)

/-- The generator `L_σ = σ T + N_σ`. -/
def signedL (p : M) (θ : Sphere) : TangentSpace I p := σ • normal I g t p + U.N p θ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The future generator with unit time component is `ℓ = σ L_σ`. -/
theorem ell_signed (p : M) (θ : Sphere) : U.ell p θ = σ • U.signedL p θ := by
  rw [signedL,smul_add,smul_smul,U.sign_sq,one_smul,ell]

variable (h : Coarea.TemporalSlab (V := V) I g J t P j)
include h

/-- `(du_σ)^♯ = b_σ⁻¹ L_σ`. -/
theorem gradient_signed (p : M) (θ : Sphere) :
    gradient I g (fun q => u (q,θ)) p = (U.b p θ)⁻¹ • U.signedL p θ := by
  rw [U.gradient_eq h,U.ell_signed,smul_smul]
  congr 1
  linear_combination (U.b p θ)⁻¹ * U.sign_sq

/-- `g(L_σ,T) = -σ` and `L_σ` is null. -/
theorem signedL_time (p : M) (θ : Sphere) : g p (U.signedL p θ) (normal I g t p) = -σ ∧
    g p (U.signedL p θ) (U.signedL p θ) = 0 := by
  have he : U.signedL p θ = σ • U.ell p θ := by
    rw [ell_signed,smul_smul,U.sign_sq,one_smul]
  obtain ⟨h₁,h₂⟩ := U.ell_null h p θ
  rw [he,map_smul (g p),smul_apply,smul_apply,map_smul,h₁,h₂]
  exact ⟨by rw [smul_eq_mul]; ring,by rw [smul_zero,smul_zero]⟩

end Phase
end Pair

/-! ### Coefficient pairs -/

/-- The coefficient pairs `L⁰(ℝ³,dξ;ℂ²)`. -/
abbrev Coefficients := Domain 3 →ₘ[(volume : Measure (Domain 3))] ℂ × ℂ

/-- A class has a Borel representative. -/
theorem Coefficients.borel (c : Coefficients) : Measurable c := c.stronglyMeasurable.measurable

/-- Every coefficient which is measurable for the completed measure belongs to exactly one class. -/
theorem Coefficients.exists_unique {f : Domain 3 → ℂ × ℂ} (hf : NullMeasurable f volume) :
    ∃! c : Coefficients, f =ᵐ[volume] c := by
  obtain ⟨k,hk,he⟩ := exists_measurable_representative hf
  refine ⟨AEEqFun.mk k hk.aestronglyMeasurable,he.trans (AEEqFun.coeFn_mk _ _).symm,fun c hc => ?_⟩
  exact AEEqFun.ext (hc.symm.trans (he.trans (AEEqFun.coeFn_mk _ _).symm))

/-- Either component can be an arbitrary scalar class. -/
theorem Coefficients.exists_components (f₁ f₂ : Domain 3 →ₘ[(volume : Measure (Domain 3))] ℂ) :
    ∃ c : Coefficients, (fun ξ => (c ξ).1) =ᵐ[volume] f₁ ∧ (fun ξ => (c ξ).2) =ᵐ[volume] f₂ := by
  refine ⟨f₁.pair f₂,?_,?_⟩
  · exact (AEEqFun.coeFn_pair f₁ f₂).mono fun ξ h => congrArg Prod.fst h
  · exact (AEEqFun.coeFn_pair f₁ f₂).mono fun ξ h => congrArg Prod.snd h

end Curvature.Strichartz
