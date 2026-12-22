import Curvature.Optical.AngularGeometry.CurvatureSmooth
import Curvature.Optical.AngularGeometry.Transported

/-!
# Transport of the angular shear and torsion on the slab

`st:first-angular:CZ-lemma` at every point of the slab, its included endpoints and every angle. The
vacuum equation enters through the angular derivatives of `α` and `β`. Their expressions in a
positive orthonormal screen frame give the stated lengths.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open Bel.Null (Index axis vectorSq squareSq)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]

section Definitions

variable {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The curvature term `2(W♭⊗β+β⊗W♭-β(W)γ)` of the shear equation. -/
def curvAlpha (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : Form (ℝ × E) :=
  (2:ℝ) • ((D.metric p (P.W p θ ϑ)).smulRight (P.beta p θ) +
    (P.beta p θ).smulRight (D.metric p (P.W p θ ϑ)) -
      P.beta p θ (P.W p θ ϑ) • (P.jet p θ).gamma)

/-- The curvature term `½(3ρW♭+3σε(·,W)-α(·,W))` of the torsion equation. -/
def curvBeta (o : D.Oriented) (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    (ℝ × E) →L[ℝ] ℝ :=
  (1/2:ℝ) • ((3 * P.rho p θ) • D.metric p (P.W p θ ϑ) +
    (3 * P.sigma o p θ) • P.rotated o p θ (P.W p θ ϑ) - (P.alpha p θ).flip (P.W p θ ϑ))

end Definitions

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)
include hp hθ

theorem curvAlpha_at : P.curvAlpha p θ ϑ = (P.optical p θ).curvAlpha ϑ (P.point p θ) := by
  rw [curvAlpha,W_at ϑ hp hθ,beta_at hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  rfl

theorem curvBeta_at (o : D.Oriented) : P.curvBeta o p θ ϑ =
    (P.optical p θ).curvBeta ϑ (D.flat p) (o.fibre p) (P.point p θ) := by
  rw [curvBeta,W_at ϑ hp hθ,alpha_at hp hθ,rho_at hp hθ,sigma_at hp hθ,rotated_at hp hθ,
    metric_at (P := P) hp hθ]
  rfl

/-- The outgoing screen Riccati equation. -/
theorem riccati : P.DP₂ θ (fun p => (P.jet p θ).chi) p (P.L p θ) =
    -D.mul p (P.jet p θ).chi (P.jet p θ).chi - (P.jet p θ).d • (P.jet p θ).chi -
      P.alpha p θ := by
  rw [DP₂_at (comp_chi (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)) hp hθ,
    mul_at (P := P) hp hθ,alpha_at hp hθ,L_at hp hθ,jet_at hp hθ]
  exact LocalOptics.riccati (mem_point hp hθ)

/-- The outgoing torsion equation. -/
theorem torsion : P.DP₁ θ (fun p => (P.jet p θ).zeta) p (P.L p θ) =
    -D.mulV p (P.jet p θ).chi ((P.jet p θ).U + (P.jet p θ).zeta) - P.beta p θ := by
  rw [DP₁_at (comp_zeta (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)) hp hθ,
    mulV_at (P := P) hp hθ,beta_at hp hθ,L_at hp hθ,jet_at hp hθ]
  exact LocalOptics.torsion (mem_point hp hθ)

variable (hv : D.Vacuum)
include hv

omit hθ hp in
private theorem chart_vacuum (θ : A) : ∀ z ∈ (P.optical p θ).interiorSet,
    Chart.ricci (P.optical p θ).g z = 0 := chart_ricci hv (preferred_atlas p) _

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hv hθ hp in
private theorem some_orientation (D : NormalSlab J E M) :
    Nonempty (Orientation ℝ (ℝ × E) Slot) :=
  ⟨Basis.orientation (e := NormalFoliation.OrientedVolume.timeFirst
    (finBasisOfFinrankEq ℝ E D.dimension))⟩

/-- `D^P_L C = -∇̸_Wχ - Cχ - χC - dC - (κ+U)(W)χ - J_{W,U}χ - 𝔯^α_W`. -/
theorem transport_dchi : P.DP₂ θ (fun p => P.dchi p θ ϑ) p (P.L p θ) =
    -P.DP₂ θ (fun p => (P.jet p θ).chi) p (P.W p θ ϑ) -
      D.mul p (P.dchi p θ ϑ) (P.jet p θ).chi - D.mul p (P.jet p θ).chi (P.dchi p θ ϑ) -
      (P.jet p θ).d • P.dchi p θ ϑ -
      ((P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).U (P.W p θ ϑ)) • (P.jet p θ).chi -
      P.act₂ p θ ϑ (P.jet p θ).chi - P.curvAlpha p θ ϑ := by
  obtain ⟨o⟩ := some_orientation D
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ o
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,G)) (n := ∞) θ
  have h := DP₂_at (comp_dchi (P := P) hψ (preferred_angle hθ) ϑ) hp hθ (P.L p θ)
  rw [turn_preferred] at h
  rw [h,DP₂_at (comp_chi (P := P) hψ (preferred_angle hθ)) hp hθ,mul_at (P := P) hp hθ,
    mul_at (P := P) hp hθ,act₂_at ϑ hp hθ,curvAlpha_at hp hθ,dchi_at ϑ hp hθ,W_at ϑ hp hθ,
    L_at hp hθ,jet_at hp hθ]
  exact LocalOptics.transport_dchi (Θ := G) ϑ (hb.at hp hθ) (chart_vacuum hv θ) (mem_point hp hθ)

/-- `D^P_L Z = -∇̸_Wζ - J_{W,U}ζ - C(U+ζ) - χ(Z+η(W,·)-dW♭) - 𝔯^β_W`. -/
theorem transport_dzeta (o : D.Oriented) : P.DP₁ θ (fun p => P.dzeta p θ ϑ) p (P.L p θ) =
    -P.DP₁ θ (fun p => (P.jet p θ).zeta) p (P.W p θ ϑ) - P.act₁ p θ ϑ (P.jet p θ).zeta -
      D.mulV p (P.dchi p θ ϑ) ((P.jet p θ).U + (P.jet p θ).zeta) -
      D.mulV p (P.jet p θ).chi (P.dzeta p θ ϑ + (P.jet p θ).eta (P.W p θ ϑ) -
        (P.jet p θ).d • D.metric p (P.W p θ ϑ)) - P.curvBeta o p θ ϑ := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,G)) (n := ∞) θ
  have h := DP₁_at (comp_dzeta (P := P) hψ (preferred_angle hθ) ϑ) hp hθ (P.L p θ)
  rw [turn_preferred] at h
  rw [h,DP₁_at (comp_zeta (P := P) hψ (preferred_angle hθ)) hp hθ,mulV_at (P := P) hp hθ,
    mulV_at (P := P) hp hθ,act₁_at ϑ hp hθ,curvBeta_at hp hθ,dchi_at ϑ hp hθ,dzeta_at ϑ hp hθ,
    W_at ϑ hp hθ,L_at hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.transport_dzeta (Θ := G) ϑ (hb.at hp hθ) (chart_vacuum hv θ) (mem_point hp hθ)

/-- The angular derivative of `α` is the curvature term of the shear equation. -/
theorem dang_alpha : P.dang₂ p (P.alpha p) θ ϑ = P.curvAlpha p θ ϑ := by
  obtain ⟨o⟩ := some_orientation D
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ o
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,G)) (n := ∞) θ
  have h := (Fibre.of_tensor (T := fun p θ => two (P.alpha p θ))
    (fun _ h => comp_alpha hψ h) hp hθ).dang ϑ hp hθ
  rw [curvAlpha_at hp hθ,dang₂,h]
  exact (hb.at hp hθ).dang_alpha (Θ := G) ϑ (chart_vacuum hv θ) (mem_point hp hθ)

/-- The angular derivative of `β` is the curvature term of the torsion equation. -/
theorem dang_beta (o : D.Oriented) : P.dang₁ p (P.beta p) θ ϑ = P.curvBeta o p θ ϑ := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,G)) (n := ∞) θ
  have h := (Fibre.of_tensor (T := fun p θ => one (P.beta p θ))
    (fun _ h => comp_beta hψ h) hp hθ).dang ϑ hp hθ
  rw [curvBeta_at hp hθ,dang₁,h]
  exact (hb.at hp hθ).dang_beta (Θ := G) ϑ (chart_vacuum hv θ) (mem_point hp hθ)

/-! ### The curvature terms in a positive frame -/

section Rows

omit hv

variable {b : Basis Slot ℝ (ℝ × E)}

/-- The components of the curvature term of the torsion equation in a positive frame. -/
theorem curvBeta_row (o : D.Oriented) (hb : P.Frame (o.fibre p) p θ b) (a : Index) :
    P.curvBeta o p θ ϑ (axis b a) = (1/2) *
      (3 * P.rho p θ * D.metric p (P.W p θ ϑ) (axis b a) +
        3 * P.sigma o p θ * ∑ c, Bel.Null.J a c * D.metric p (P.W p θ ϑ) (axis b c) -
          ∑ c, P.alpha p θ (axis b a) (axis b c) * D.metric p (P.W p θ ϑ) (axis b c)) := by
  rw [curvBeta_at hp hθ,rho_at hp hθ,sigma_at hp hθ,alpha_at hp hθ,W_at ϑ hp hθ,
    metric_at (P := P) hp hθ]
  exact (hb.at hp hθ).curvBeta_row (Θ := G) ϑ (mem_point hp hθ) a

/-- The curvature term of the shear equation has length `2√2|W||β|`. -/
theorem curvAlpha_length {o : Orientation ℝ (ℝ × E) Slot} (hb : P.Frame o p θ b) :
    √(squareSq (.of fun a c => P.curvAlpha p θ ϑ (axis b a) (axis b c))) =
      2 * √2 * √(vectorSq fun a => D.metric p (P.W p θ ϑ) (axis b a)) *
        √(vectorSq fun a => P.beta p θ (axis b a)) := by
  rw [curvAlpha_at hp hθ,beta_at hp hθ,W_at ϑ hp hθ,metric_at (P := P) hp hθ]
  exact (hb.at hp hθ).curvAlpha_length (Θ := G) ϑ (mem_point hp hθ)

/-- The curvature term of the torsion equation has length at most `3/2|W|(|ρ|+|σ|+|α|)`. -/
theorem curvBeta_length (o : D.Oriented) (hb : P.Frame (o.fibre p) p θ b) :
    √(vectorSq fun a => P.curvBeta o p θ ϑ (axis b a)) ≤
      3/2 * √(vectorSq fun a => D.metric p (P.W p θ ϑ) (axis b a)) *
        (|P.rho p θ| + |P.sigma o p θ| +
          √(squareSq (.of fun a c => P.alpha p θ (axis b a) (axis b c)))) := by
  rw [curvBeta_at hp hθ,rho_at hp hθ,sigma_at hp hθ,alpha_at hp hθ,W_at ϑ hp hθ,
    metric_at (P := P) hp hθ]
  exact (hb.at hp hθ).curvBeta_length (Θ := G) ϑ (mem_point hp hθ)

end Rows

end Curvature.Optical.AngularGeometry.PositivePhase
