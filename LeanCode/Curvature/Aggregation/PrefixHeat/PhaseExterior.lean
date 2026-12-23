import Curvature.Aggregation.PrefixHeat.ShellBounds
import Curvature.Aggregation.Prepared.Exterior

/-!
# The exterior field on the original labels

Steps 1 and 2 of `st:fd147-3:exterior`. The bounds of field (2) in `st:angular:faces` are stated for
one increasing phase on a normal slab over `ℝ³`. They hold for `u_-` on the products of `D₀` with a
constant which is chosen after fields (1)–(3) and before the multipliers, the product and the size.
-/

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Exterior.RoundJets (angular length mixed)
open Initial.Annulus (Parameters)
open Initial.CapArea (Frame)
open Mixed (derivs)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (coefMatrix mixed_none)
open Optical.JetProducts (jet)
open Optical.Lapse.FixedExterior (Envelope outside shell shell_radius JointOn)
open Optical.NormalData (minus)
open Optical.SlabCalculus (box)
open Sobolev (MultiIndex axis)

/-! ### The field -/

section Fields

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-- The remainder `ρ_ext(t,x,ω) = u(t,x,ω) - t - x·ω`. -/
def remainderField (t : ℝ) (z : Space × Sphere) : ℝ := P.u (t,z.1,z.2) - t - ⟪z.1,(z.2 : Space)⟫

/-- The list of the components `g_t(N,e_i)` in the frame `e_i = ∑_j (g_t^{-1/2})_{ji}∂_j`. -/
def normalList (x : ℝ × Space) (θ : Sphere) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => D.slice x (PhaseSlab.normal P x θ)
    (Initial.Continuity.frame (coefMatrix (D.slice x)) i)

end Fields

/-- The bounds of field (2) in `st:angular:faces` on `|x| > R₀` at the constant `K` and the size
`η`, for an increasing phase of a normal slab over `ℝ³` and the frame
`e_i = ∑_j (g_t^{-1/2})_{ji}∂_j`. -/
structure PhaseExterior {S : ℝ} {hS : 0 < S}
    {D : NormalSlab (Time.Domain.closedInterval hS) Space Space} (P : SpherePhase D)
    (R₀ η K : ℝ) (E : ℤ → ℝ) : Prop where
  envelope : Envelope R₀ (K * η) E
  phase_le : ∀ t ∈ Icc 0 S, ∀ (γ : MultiIndex 3) (d : ℕ), ∑ i, γ i ≤ 5 → d ≤ 5 →
    ∑ i, γ i + d ≤ 6 → ∀ j : ℤ, ∀ x ∈ outside R₀, x ∈ shell j → ∀ (θ : Sphere) (b : Frame θ),
      length b (mixed (remainderField P t) γ d x θ) ≤
        K * ((2:ℝ)^j)^(-(1/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  wave_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ j : ℤ, ∀ x ∈ outside R₀,
    x ∈ shell j → ∀ θ, |derivs axis γ (fun y => box D (P.phase θ) (t,y)) x| ≤
      K * ((2:ℝ)^j)^(-(3/2:ℝ) - (∑ i, γ i : ℕ)) * E j
  wave_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ j : ℤ, ∀ x ∈ outside R₀, x ∈ shell j →
    ∀ (θ : Sphere) (b : Frame θ),
      length b (mixed (fun z => box D (P.phase z.2) (t,z.1)) 0 d x θ) ≤
        K * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j
  metric_le : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀,
    ‖derivs axis γ (fun y => coefMatrix (D.slice (t,y))) x‖ ≤ K ∧
      ‖derivs axis γ (fun y => (coefMatrix (D.slice (t,y)))⁻¹) x‖ ≤ K
  lapse_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ∀ θ,
    |derivs axis γ (fun y => P.b (t,y) θ) x| ≤ K ∧
      |derivs axis γ (fun y => P.b (t,y) θ - 1) x| ≤ K
  normal_space : ∀ t ∈ Icc 0 S, ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside R₀, ∀ θ,
    ‖derivs axis γ (fun y => normalList P (t,y) θ) x‖ ≤ K
  lapse_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ x ∈ outside R₀, ∀ (θ : Sphere) (b : Frame θ),
    length b (mixed (fun z => P.b (t,z.1) z.2) 0 d x θ) ≤ K ∧
      length b (mixed (fun z => P.b (t,z.1) z.2 - 1) 0 d x θ) ≤ K
  normal_angle : ∀ t ∈ Icc 0 S, ∀ d : ℕ, d ≤ 4 → ∀ x ∈ outside R₀, ∀ (θ : Sphere) (b : Frame θ),
    length b (mixed (fun z => normalList P (t,z.1) z.2) 0 d x θ) ≤ K

/-- For the phase of a signed prefix this is the exterior field of the prefix. -/
theorem PhaseExterior.signed {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {C : PrefixChoices p} {S η K : ℝ} {E : ℤ → ℝ} {X : SignedPrefix C S η}
    (h : PhaseExterior X.phase C.R₀ η K E) : X.ExteriorField K E where
  envelope := h.envelope
  phase_le := h.phase_le
  wave_space := h.wave_space
  wave_angle := h.wave_angle
  metric_le := h.metric_le
  lapse_space := h.lapse_space
  normal_space := h.normal_space
  lapse_angle := h.lapse_angle
  normal_angle := h.normal_angle

/-! ### Slices of joint functions -/

namespace PrefixHeat

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Space × Sphere → V}

theorem joint_space (hF : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ F) (θ : Sphere) :
    ContDiff ℝ ∞ fun y => F (y,θ) :=
  contMDiff_iff_contDiff.mp (hF.comp (contMDiff_id.prodMk contMDiff_const))

theorem joint_angle (hF : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ F) (x : Space) :
    ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ fun ν => F (x,ν) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

theorem spatial_length (hF : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,V) ∞ F) (x : Space) {θ : Sphere}
    (b : Frame θ) (γ : MultiIndex 3) :
    length b (mixed F γ 0 x θ) = ‖derivs axis γ (fun y => F (y,θ)) x‖ :=
  length_spatial isOpen_univ (hF.contMDiffOn : JointOn univ F) (mem_univ x) b γ

end PrefixHeat

end Curvature.Aggregation
