import Curvature.Optical.Buffer.Angular.Prefix
import Curvature.Optical.InitialCap.Slab.AngularTraces

/-!
# Choices for the common buffer and the transported graph

The choices of Definition `depth:common-cap`, made before all data. The preparation of the buffer
contains the cap seed with its strips and profiles, the exterior witnesses, the radius `R_*` and
the cutoffs. The threshold `η_*` and the constant `C_{r₀}` are the witnesses of Theorem
`st:a19-angular-cap:traces` for this seed, so they are functions of the choices.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Parabolic.Graph (Ambient)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The threshold `η_*` of Theorem `st:a19-angular-cap:traces`. -/
def angularThreshold (P : Choices p) : ℝ := (angular_traces P).choose

/-- The constant of `d_P d_ω b₀` in Theorem `st:a19-angular-cap:traces`(2). -/
def lapseCost (P : Choices p) : ℝ := (angular_traces P).choose_spec.choose

/-- The constant `C_r` of Theorem `st:a19-angular-cap:traces`(1) for balls of radius `r`. -/
def defectCost (P : Choices p) : ℝ → ℝ := (angular_traces P).choose_spec.choose_spec.choose

theorem angular_witness (P : Choices p) :
    angularThreshold P ∈ Ioc (0:ℝ) (min p.η₁ P.threshold) ∧ 0 < lapseCost P ∧
      (∀ ρ, 0 < ρ → 0 < defectCost P ρ) ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
        {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x),
        D.d.η.toReal ≤ angularThreshold P →
          AngularTraces (slice P D hs B hn hp) (lapseCost P) (defectCost P) D.d.η.toReal ∧
          AngularTraces (slice P D hs B hn hp).reflect (lapseCost P) (defectCost P)
            D.d.η.toReal :=
  (angular_traces P).choose_spec.choose_spec.choose_spec

/-- The choices of Definition `depth:common-cap`. The metric comparison constant `Λ` is the one of
the exterior parameters `par`, and the Fourier and heat profiles of the graph are the cap profiles
`seed.fourier` and `seed.heat` of the seed. The number `Ccap` is a parameter for the three initial
inequalities of the sharp prefix, which are not part of the graph record. -/
structure CommonChoices (p : Parameters A) extends Buffer.Preparation p where
  I₀ : ℝ
  K₀ : ℝ
  one_le_K₀ : 1 ≤ K₀
  Ccap : ℝ
  one_le_Ccap : 1 ≤ Ccap

namespace CommonChoices

/-- The choices exist for every cap seed, all exterior constants with starting radius eight, every
cutoff profile and all numerical parameters, with `R_*` as large as desired. -/
theorem exists_choices (s : Choices p) (q : Exterior.Parameters) (hq : Exterior.radius q.jIn = 8)
    (φ : Buffer.Step) (R₀ I₀ : ℝ) {K₀ C : ℝ} (hK : 1 ≤ K₀) (hC : 1 ≤ C) :
    ∃ P : CommonChoices p, P.seed = s ∧ P.par = q ∧ P.step = φ ∧ R₀ ≤ P.R ∧
      P.I₀ = I₀ ∧ P.K₀ = K₀ ∧ P.Ccap = C := by
  obtain ⟨P,h₁,h₂,h₃,h₄,-⟩ := Buffer.Preparation.exists_preparation s q hq φ R₀
  exact ⟨⟨P,I₀,K₀,hK,C,hC⟩,h₁,h₂,h₃,h₄,rfl,rfl,rfl⟩

variable (P : CommonChoices p)

/-- The radius `r₀ = 2a_opt²(r₂+√Λ)+1` with `a_opt = 2√Λ` and `r₂ = a_opt(3a_optR_*+1)+3`. -/
def capRadius : ℝ :=
  2*(2*√P.par.Λ)^2*(2*√P.par.Λ*(3*(2*√P.par.Λ)*P.R+1)+3+√P.par.Λ)+1

theorem capRadius_pos : 0 < P.capRadius := by
  have h := P.R_pos
  have h' := Real.sqrt_nonneg P.par.Λ
  unfold capRadius
  positivity

/-- The constant `C_{r₀}` of the projected Hessian on the ball of radius `r₀`. It is fixed by the
seed, `Λ` and `R_*`. -/
def capCost : ℝ := defectCost P.seed P.capRadius

/-- The choices of `st:fb093-1:angular-prefix` with the same preparation, profiles and angular cap
witnesses, for sharp and ordinary constants. -/
def angular {Ks Kb : ℝ} (hs : 1 ≤ Ks) (hb : 1 ≤ Kb) : Buffer.AngularChoices p where
  toPreparation := P.toPreparation
  I₀ := P.I₀
  cutoff := P.seed.fourier
  profiles := P.seed.heat
  Ks := Ks
  Kb := Kb
  one_le_Ks := hs
  one_le_Kb := hb
  capThreshold := angularThreshold P.seed
  threshold_pos := (angular_witness P.seed).1.1
  threshold_le := (angular_witness P.seed).1.2
  capCost := P.capCost
  cost_pos := (angular_witness P.seed).2.2.1 _ P.capRadius_pos

theorem angular_radius {Ks Kb : ℝ} (hs : 1 ≤ Ks) (hb : 1 ≤ Kb) :
    (P.angular hs hb).capRadius = P.capRadius := by
  simp only [Buffer.AngularChoices.capRadius,Buffer.AngularChoices.labelRadius,
    Buffer.AngularChoices.supportRadius,Buffer.AngularChoices.opticalRatio,capRadius,angular]
  ring

end CommonChoices
end Curvature.Optical.InitialCap
