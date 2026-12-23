import Curvature.LowReference.Export.Result
import Curvature.LowReference.LabelTransport.Conjugation
import Curvature.Registration.Prefix.Labels
import Curvature.Registration.UnitAtoms.Represent

/-!
# The objects of the transport to the unit labels

For Lemma `st:fd180-6:transport`. The entry `V = (d^W B_l)^α_β` of a normalized product, the
branches of its complex wave identity on `I = [0,1]` over the labels `Γ = {±1} ⊔ ({±1} × I)` and the
properties of the exported family `f^q_γ(ξ) = δ 𝒞_κ f_γ(ξ)` with `κ = q σ_γ` and `δ = s_α s_β`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology ComplexConjugate
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Space Sphere σ)
open Atoms (FourierScale.ordinary)
open Atoms.Radial (W product raw transform)
open Export (frameSign)
open Initial.Annulus (Parameters)
open Registration (UnitCoefficient UnitSlab)
open Registration.Prefix (Labels.Γ Labels.sign Labels.signed Labels.sources Labels.time Labels.ν)
open Registration.UnitTime (sign)
open Selected (BufferNumbers SelectedProduct)
open Terminal (InputChoices PreparedInput)

universe u

/-- The sign `σ_γ` as an index of the two signed phases -/
def signOf (γ : Labels.Γ) : Strategy.Sign := ⟨Labels.sign γ,Labels.signed γ⟩

/-- The mixed entry `(d^w B_l)^α_β` of the potential of a unit slab. The derivatives in the spatial
frame act rightmost first. -/
def entry {terminal : Bool} (S : UnitSlab.{u} terminal) {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3)
    (α β : Fin 4) (p : S.M) : ℝ :=
  Connection.word (𝓡∂ 4) (List.ofFn fun i => S.C.e (w i).succ) (S.potential.B l) p α β

section Product

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1)

/-- The mixed entry `V = (d^w B_l)^α_β` on the normalized product. -/
def productEntry {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β : Fin 4) (p : R.M) : ℝ :=
  Connection.word (𝓡∂ 4) (List.ofFn fun i => R.slab.e (w i).succ) (R.forwardPotential.B l) p α β

/-- The scalar integrand `1_{t ≥ s_γ} i (e_μ u_{σ_γ,ω}) G(γ,ω,u_{σ_γ,ω})` of the complex
differentiated wave identity on `I = [0,1]`, where G is a joint version of `𝒫f_γ`. -/
def branch (G : Labels.Γ × (Sphere × ℝ) → ℂ) (μ : Fin 4) (p : R.M) (z : Labels.Γ × Sphere) : ℂ :=
  if (Labels.time z.1).val ≤ R.t p then
    Complex.I * (Connection.D (𝓡∂ 4) (R.slab.e μ)
      (fun q => R.spacePhases.u (signOf z.1) (q,z.2)) p : ℂ) *
        G (z.1,(z.2,R.spacePhases.u (signOf z.1) (p,z.2)))
  else 0

/-- The hypothesis of `st:fd180-6:transport`: a strongly measurable family `f_γ ∈ 𝒲` of finite
integrated norm gives the complex differentiated identity of `st:a25-short-atoms:wave` on
`I = [0,1]` for the four directions of V, with absolutely convergent scalar integrals. -/
structure WaveIdentity (f : Labels.Γ → W) (V : R.M → ℝ) : Prop where
  strong : StronglyMeasurable f
  finite : ∫⁻ γ, ‖f γ‖ₑ ∂Labels.ν < ⊤
  identity : ∃ G : Labels.Γ × (Sphere × ℝ) → ℂ, Measurable G ∧
    (∀ᵐ γ ∂Labels.ν, transform (f γ) =ᵐ[product] fun x => G (γ,x)) ∧
    ∀ μ : Fin 4, ∀ᵐ p ∂R.slab.dM, Integrable (branch R G μ p) (Labels.ν.prod σ) ∧
      (Connection.D (𝓡∂ 4) (R.slab.e μ) V p : ℂ) =
        ∫ γ, ∫ θ, branch R G μ p (γ,θ) ∂σ ∂Labels.ν

/-- The properties of the exported family `f^q_γ(ξ) = δ 𝒞_κ f_γ(ξ)`, where F is a joint
representative of f. -/
structure Transported (b : Bool) (α β : Fin 4) (f : Labels.Γ → W) (F : Labels.Γ × Space → ℂ)
    (Q : UnitCoefficient (Labels.sources (R.exportedPhases b))) : Prop where
  /-- `f^q_γ(ξ) = δ 𝒞_κ f_γ(ξ)` with `δ = s_α s_β` and `κ = q σ_γ` -/
  spectral : ∀ γ ξ, Q.f (γ,ξ) = ((frameSign b α * frameSign b β : ℝ) : ℂ) *
    conjugate (sign b * Labels.sign γ) (F (γ,ξ))
  /-- The representatives vanish at the origin. -/
  zero : ∀ γ, Q.f (γ,0) = 0
  /-- The weighted section class of every label is the one of the spectral representative. -/
  rep : ∀ γ, ⇑(Q.c.z γ) =ᵐ[volume] W.weight fun ξ => Q.f (γ,ξ)
  norm : ∀ γ, ‖Q.c.z γ‖ = ‖f γ‖
  /-- The integrated norm is `∫ ‖f_γ‖_𝒲 dν`. -/
  budget : Q.c.budget = ∫⁻ γ, ‖f γ‖ₑ ∂Labels.ν
  /-- The radial representative is the ordinary positive-kernel integral at every label and angle
  whose radial input lies in `L¹ ∩ L²`. -/
  ordinary : ∀ γ θ, Integrable (fun r => raw (fun ξ => Q.f (γ,ξ)) (θ,r)) →
    MemLp (fun r => raw (fun ξ => Q.f (γ,ξ)) (θ,r)) 2 → ∀ v, Q.profile.fibre (γ,θ) v =
      FourierScale.ordinary (fun r => raw (fun ξ => Q.f (γ,ξ)) (θ,r)) v

end Product

end Curvature.LowReference.LabelTransport
