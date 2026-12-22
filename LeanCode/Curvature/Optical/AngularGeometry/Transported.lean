import Curvature.Optical.AngularGeometry.Algebra
import Curvature.Optical.AngularGeometry.Shear

/-!
# Transport of the angular variations on the slab

`st:first-angular:W-lemma`, `st:first-angular:commutator-lemma`, `st:first-angular:q-lemma` and
`st:first-angular:full-lemma`, at every point of the slab and every angle. No curvature assumption
enters these identities.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (ϑ : TangentSpace 𝓘(ℝ,G) θ)
include hp hθ

/-! ### The angular normal -/

theorem cov_W (X : ℝ × E) : D.cov p (fun p => P.W p θ ϑ) X =
    (P.optical p θ).cov ((P.optical p θ).W ϑ) (P.point p θ) X := by
  have h := (comp_W (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).cov_at hp hθ X
  rwa [turn_preferred] at h

/-- `D_L W = -χW - dW - U(W)L`. -/
theorem transport_W : D.cov p (fun p => P.W p θ ϑ) (P.L p θ) =
    -D.sharp p ((P.jet p θ).chi (P.W p θ ϑ)) - (P.jet p θ).d • P.W p θ ϑ -
      (P.jet p θ).U (P.W p θ ϑ) • P.L p θ := by
  rw [cov_W hp hθ,W_at ϑ hp hθ,L_at hp hθ,sharp_at (P := P) hp hθ,jet_at hp hθ]
  exact LocalOptics.transport_W (Θ := G) ϑ (mem_point hp hθ)

/-- `D^P_L W = -χW - dW`. -/
theorem transport_W_screen : P.DV θ (fun p => P.W p θ ϑ) p (P.L p θ) =
    -D.sharp p ((P.jet p θ).chi (P.W p θ ϑ)) - (P.jet p θ).d • P.W p θ ϑ := by
  rw [PositivePhase.DV,cov_W hp hθ,proj_at hp hθ,W_at ϑ hp hθ,L_at hp hθ,
    sharp_at (P := P) hp hθ,jet_at hp hθ]
  exact LocalOptics.transport_W_screen (Θ := G) ϑ (mem_point hp hθ)

/-- `D_X W = C(X,·)♯ - κ(X)W - g(X,W)ζ♯ - χ(X,W)N - η(X,W)L` for screen vectors `X`. -/
theorem section_W {X : ℝ × E} (hX : P.proj p θ X = X) : D.cov p (fun p => P.W p θ ϑ) X =
    D.sharp p (P.dchi p θ ϑ X) - (P.jet p θ).kappa X • P.W p θ ϑ -
      D.metric p X (P.W p θ ϑ) • D.sharp p (P.jet p θ).zeta -
        (P.jet p θ).chi X (P.W p θ ϑ) • P.N p θ - (P.jet p θ).eta X (P.W p θ ϑ) • P.L p θ := by
  rw [proj_at hp hθ] at hX
  rw [cov_W hp hθ,W_at ϑ hp hθ,L_at hp hθ,N_at hp hθ,dchi_at ϑ hp hθ,sharp_at (P := P) hp hθ,
    sharp_at (P := P) hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.section_W (Θ := G) ϑ (mem_point hp hθ) hX

/-- `D_B W = 2Z♯ + χW + νW + (κ(W)+v(W))L - 2ζ(W)N`. -/
theorem incoming_W : D.cov p (fun p => P.W p θ ϑ) (P.B p θ) =
    (2:ℝ) • D.sharp p (P.dzeta p θ ϑ) + D.sharp p ((P.jet p θ).chi (P.W p θ ϑ)) +
      (P.jet p θ).nu • P.W p θ ϑ +
        ((P.jet p θ).kappa (P.W p θ ϑ) + (P.jet p θ).v (P.W p θ ϑ)) • P.L p θ -
          (2*(P.jet p θ).zeta (P.W p θ ϑ)) • P.N p θ := by
  rw [cov_W hp hθ,W_at ϑ hp hθ,L_at hp hθ,B_at hp hθ,N_at hp hθ,dzeta_at ϑ hp hθ,
    sharp_at (P := P) hp hθ,sharp_at (P := P) hp hθ,jet_at hp hθ]
  exact LocalOptics.incoming_W (Θ := G) ϑ (mem_point hp hθ)

/-! ### The commutator -/

/-- `𝔡(D^P_L F) - D^P_L(𝔡F) = ∇̸_W F + J_{W,U}F` for covariant screen tensors of every rank. -/
theorem commutator {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hF : P.ScreenField F) :
    P.dang p (fun θ' => P.DP θ' (fun p' => F p' θ') p (P.L p θ')) θ ϑ -
        P.DP θ (fun p' => P.dang p' (F p') θ ϑ) p (P.L p θ) =
      P.DP θ (fun p' => F p' θ) p (P.W p θ ϑ) + P.act p θ ϑ (F p θ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hF' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hF.smooth.comp hψ hθ'
  have h₁ := Fibre.of_tensor (T := fun p θ' => P.DP θ' (fun p' => F p' θ') p (P.L p θ'))
    (fun θ' hθ' => (hF' θ' hθ').DP hθ' (comp_L hψ hθ')) hp hθ
  have h₂ := (Tensor.dang (T := F) hF' (preferred_angle hθ) ϑ).DP_at hp hθ (P.L p θ)
  rw [turn_preferred] at h₂
  rw [h₁.dang ϑ hp hθ,h₂,(hF' θ (preferred_angle hθ)).DP_at hp hθ,act_at ϑ hp hθ,W_at ϑ hp hθ,
    L_at hp hθ,(hF.smooth.fibre hp hθ).value θ (preferred_angle hθ)]
  exact LocalOptics.commutator (Θ := G) ϑ (hF.chart (preferred_atlas p) hψ) (mem_point hp hθ)

/-- `𝔡(D^P_L Y) - D^P_L(𝔡Y) = ∇̸_W Y + U(Y)W - γ(W,Y)U♯` for screen vectors. -/
theorem commutator_vector {Y : ℝ × M → A → ℝ × E} (hY : P.JointVector Y)
    (hs : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ ∈ O, P.proj p θ (Y p θ) = Y p θ) :
    P.dangV p (fun θ' => P.DV θ' (fun p' => Y p' θ') p (P.L p θ')) θ ϑ -
        P.DV θ (fun p' => P.dangV p' (Y p') θ ϑ) p (P.L p θ) =
      P.DV θ (fun p' => Y p' θ) p (P.W p θ ϑ) + (P.jet p θ).U (Y p θ) • P.W p θ ϑ -
        D.metric p (P.W p θ ϑ) (Y p θ) • D.sharp p (P.jet p θ).U := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hY' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hY.comp hψ hθ'
  have h₁ := Fibre.of_vector (Y := fun p θ' => P.DV θ' (fun p' => Y p' θ') p (P.L p θ'))
    (fun θ' hθ' => (hY' θ' hθ').DV hθ' (comp_L hψ hθ')) hp hθ
  have h₂ := (Vector.dangV (Y := Y) hY' (preferred_angle hθ) ϑ).cov_at hp hθ (P.L p θ)
  rw [turn_preferred] at h₂
  have hs' : ∀ q ∈ (P.optical p θ).R, (P.optical p θ).proj q
      (vectorIn (preferred p) (chartAt G θ) Y q) = vectorIn (preferred p) (chartAt G θ) Y q := by
    intro q hq
    obtain ⟨p',θ',hp',hx',hθ',rfl⟩ := P.of_chart hq
    have h₃ := ((hY' θ' hθ').proj hθ').value _ (preferred_atlas p) p' hp' hx'
    rw [hs p' hp' θ' hθ'.2,(hY' θ' hθ').value _ (preferred_atlas p) p' hp' hx'] at h₃
    exact h₃.symm
  rw [h₁.dangV ϑ hp hθ,PositivePhase.DV,PositivePhase.DV,h₂,
    (hY' θ (preferred_angle hθ)).cov_at hp hθ,W_at ϑ hp hθ,L_at hp hθ,proj_at hp hθ,
    jet_at hp hθ,metric_at (P := P) hp hθ,sharp_at (P := P) hp hθ,
    (hY.fibre hp hθ).value θ (preferred_angle hθ)]
  exact LocalOptics.commutator_vector (Θ := G) ϑ (hY _ (preferred_atlas p) _ hψ) hs'
    (mem_point hp hθ)

/-! ### The angular derivative of the optical lapse -/

theorem diff_bdot (X : ℝ × E) : NormalSlab.diff J (fun p => P.bdot p θ ϑ) p X =
    (P.optical p θ).D ((P.optical p θ).bdot ϑ) (P.point p θ) X := by
  have h := (comp_bdot (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ).diff_at hp hθ X
  rwa [turn_preferred] at h

theorem gradP_bdot_at : P.gradP θ (fun p => P.bdot p θ ϑ) p =
    (P.optical p θ).gradP ((P.optical p θ).bdot ϑ) (P.point p θ) := by
  have h := gradP_at (comp_bdot (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ) ϑ) hp hθ
  rwa [turn_preferred] at h

theorem diff_b (X : ℝ × E) : NormalSlab.diff J (fun p => P.b p θ) p X =
    (P.optical p θ).D (P.optical p θ).b (P.point p θ) X :=
  (comp_b (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)).diff_at hp hθ X

/-- `Lq = -dq - b(ζ+U)(W)`. -/
theorem transport_bdot : NormalSlab.diff J (fun p => P.bdot p θ ϑ) p (P.L p θ) =
    -((P.jet p θ).d * P.bdot p θ ϑ) -
      P.b p θ * ((P.jet p θ).zeta (P.W p θ ϑ) + (P.jet p θ).U (P.W p θ ϑ)) := by
  rw [diff_bdot hp hθ,W_at ϑ hp hθ,L_at hp hθ,b_at hp hθ,bdot_at ϑ hp hθ,jet_at hp hθ]
  exact LocalOptics.transport_bdot (Θ := G) ϑ (mem_point hp hθ)

/-- `𝔡(∇̸b) = ∇̸q - (Nb)W♭`. -/
theorem dang_gradP_b : P.dang₁ p (fun θ' => P.gradP θ' (fun p' => P.b p' θ') p) θ ϑ =
    P.gradP θ (fun p' => P.bdot p' θ ϑ) p -
      NormalSlab.diff J (fun p' => P.b p' θ) p (P.N p θ) • D.metric p (P.W p θ ϑ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  rw [(gradP_fibre (f := P.b) (fun _ hθ' => comp_b hψ hθ') hp hθ).dang₁ ϑ hp hθ,
    gradP_bdot_at hp hθ,diff_b hp hθ,W_at ϑ hp hθ,N_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.dang_gradP_b (Θ := G) ϑ (mem_point hp hθ)

/-- `∇̸q = (Nb+bδ)W♭ + q(ζ-κ) + b(Z-η(W,·))`. -/
theorem gradP_bdot : P.gradP θ (fun p' => P.bdot p' θ ϑ) p =
    (NormalSlab.diff J (fun p' => P.b p' θ) p (P.N p θ) + P.b p θ * (P.jet p θ).delta) •
        D.metric p (P.W p θ ϑ) + P.bdot p θ ϑ • ((P.jet p θ).zeta - (P.jet p θ).kappa) +
      P.b p θ • (P.dzeta p θ ϑ - (P.jet p θ).eta (P.W p θ ϑ)) := by
  rw [gradP_bdot_at hp hθ,diff_b hp hθ,W_at ϑ hp hθ,N_at hp hθ,b_at hp hθ,bdot_at ϑ hp hθ,
    dzeta_at ϑ hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact LocalOptics.gradP_bdot (Θ := G) ϑ (mem_point hp hθ)

end Curvature.Optical.AngularGeometry.PositivePhase
