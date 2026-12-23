import Curvature.ProductSlab.SliceGeometry
import Curvature.ProductSlab.Trim
import Mathlib.Data.EReal.Operations

/-!
# Analytic bounds on a cut

Definition `st:fd156-1:cut`. A cut is a window with bounds for the lapse and the slice metrics. The
analytic conditions are the energy balance of every face over the cut, the `L⁴` bound on its
sections and the Sobolev bounds for compact scalars and covectors on its slices. The coefficient
condition bounds eight norms of the connection and of the lapse. The multiplier condition bounds
the contractions of the connection matrices with the spatial derivatives of every test. Extended
norms are used throughout, with `0 · ∞ = 0`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test stress bulk connection)
open Optical.NormalizedPhase.Interval
open Restart.Completed (length length₂ covariant)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The constant `C₁ = 10⁴K²`. -/
def C₁ (K : ℝ) : ℝ := 10 ^ 4 * K ^ 2

/-- The threshold `η₀(K) = (40KC₁)⁻¹`. -/
def η₀ (K : ℝ) : ℝ := (40 * K * C₁ K)⁻¹

variable {S : ℝ}

namespace Framed

variable (D : Framed S) (W : Window S)

/-- The bounds `1/2 ≤ n ≤ 1` and `λ⁻¹e ≤ g(t) ≤ λe` on the window, with real `λ, K ≥ 1`. -/
structure Cut (lam K : ℝ) : Prop where
  one_le_lam : 1 ≤ lam
  one_le : 1 ≤ K
  lapse : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1
  metric : ∀ (r : W.J) (x v : Space),
    lam⁻¹ * ‖v‖ ^ 2 ≤ D.form W r x v v ∧ D.form W r x v v ≤ lam * ‖v‖ ^ 2

/-- The integral of the density `Q(T,T)` over the part of a region at time r. -/
def cap (R : Set (W.J × Space)) (f : W.J × Space → ℝ) (r : W.J) : ℝ :=
  ∫ x in slice r ⁻¹' R, stress (g := D.metric W) f (r,x) ((D.setting W).e 0 (r,x))
    ((D.setting W).e 0 (r,x)) ∂D.μ (D.time W r)

/-- The integral of `F Tφ + ½ Q^{αγ} π_{αγ}` over a region. -/
def source (R : Set (W.J × Space)) (f : W.J × Space → ℝ) : ℝ :=
  ∫ q in R, bulk (D.setting W) f q ∂D.vol W

/-- Condition (iii) at K, the Sobolev bounds for compact smooth real scalars and covectors on every
slice, with metric lengths and the Levi-Civita derivative of the slice. The inclusion of the real
and complex gradient completions is `Framed.completion_bound`. -/
structure Sobolev (K : ℝ) : Prop where
  scalar : ∀ (r : W.J) (f : Space → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    eLpNorm f 6 (D.μ (D.time W r)) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => length (D.form W r x) (fderiv ℝ f x)) 2 (D.μ (D.time W r))
  covector : ∀ (r : W.J) (U : Space → Space →L[ℝ] ℝ), ContDiff ℝ ∞ U → HasCompactSupport U →
    eLpNorm (fun x => length (D.form W r x) (U x)) 6 (D.μ (D.time W r)) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => length₂ (D.form W r x) (covariant (D.form W r) U (fderiv ℝ U) x)) 2
        (D.μ (D.time W r))

/-- The left side of the coefficient condition. Intersection norms are sums of slice norms. -/
def coefficientSize : ℝ≥0∞ :=
  timeNorm W ⊤ (fun r => D.norm W 2 (spatialLen (D.setting W)) r +
    D.norm W 3 (spatialLen (D.setting W)) r + D.norm W 6 (spatialLen (D.setting W)) r) +
  D.mixed W ⊤ 2 (spatialGradLen (D.setting W)) +
  timeNorm W ⊤ (fun r => D.norm W 4 (temporalLen (D.setting W)) r +
    D.norm W 6 (temporalLen (D.setting W)) r) +
  D.mixed W ⊤ 2 (temporalGradLen (D.setting W)) +
  D.mixed W 2 ⊤ (temporalLen (D.setting W)) +
  D.mixed W 2 (42/13) (temporalTimeLen (D.setting W)) +
  timeNorm W ⊤ (fun r => D.norm W 3 (lapseLen (D.setting W)) r +
    D.norm W ⊤ (lapseLen (D.setting W)) r) +
  D.mixed W ⊤ 2 (gradLen (D.setting W) ((D.setting W).T (D.n W)))

/-- The coefficient condition at `b ≥ 0`. -/
structure Coefficients (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  bound : D.coefficientSize W ≤ ENNReal.ofReal b

/-- The contraction `∑_j (A_j)_{αγ} e_j f` with the lowered connection matrices. -/
def contraction (α γ : Fin 4) (f : W.J × Space → ℝ) (q : W.J × Space) : ℝ :=
  ∑ j : Fin 3, connection (D.setting W) j.succ q α γ * (D.setting W).d f q j

end Framed

namespace Face

variable {D : Data S} {W : Window S} (H : Face D W)

/-- The initial time of a face. -/
def first : W.J := ⟨H.r,H.sub (left_mem_Icc.mpr H.lt.le)⟩

/-- The final time of a face. -/
def last : W.J := ⟨H.r',H.sub (right_mem_Icc.mpr H.lt.le)⟩

/-- The flux `½ ∫_H (|ℓφ|² + |∇_Pφ|²) dν_H`. -/
def flux (f : W.J × Space → ℝ) : ℝ≥0∞ :=
  (1/2) * ∫⁻ q, ENNReal.ofReal (H.ray f q ^ 2 + H.screen f q ^ 2) ∂H.measure

/-- The identity (H0) on the interval of the face with the region `{w ≤ c, r ≤ t ≤ r'}`. As an
identity of extended reals it forces the flux to be finite. -/
def Balance : Prop := ∀ f : W.J × Space → ℝ, Test A f →
  (D.cap W H.region f H.last : EReal) + (H.flux f : EReal) =
    ((D.cap W H.region f H.first - D.source W H.region f : ℝ) : EReal)

end Face

namespace Data

variable (D : Data S) (W : Window S)

/-- Condition (i), the energy balance of every face over the window. -/
def Balance : Prop := ∀ H : Face D W, H.Balance

/-- Condition (ii) at K, the `L⁴` bound on the sections of the faces. -/
def Sections (K : ℝ) : Prop := ∀ (H : Face D W) (r : W.J), r.val ∈ Icc H.r H.r' →
  ∀ f : Space → ℝ, ContDiff ℝ ∞ f → eLpNorm f 6 (D.μ (D.time W r)) < ⊤ →
    eLpNorm (fun x => length (D.form W r x) (fderiv ℝ f x)) 2 (D.μ (D.time W r)) < ⊤ →
    eLpNorm f 4 (D.area W H.σ H.θ H.c r) ^ 4 ≤ ENNReal.ofReal K *
      eLpNorm f 6 (D.μ (D.time W r)) ^ 3 *
        eLpNorm (fun x => length (D.form W r x) (fderiv ℝ f x)) 2 (D.μ (D.time W r))

/-- The norm `sup_H ‖∇_P f‖_{L²(H)} + sup_t ‖df(t)‖₂` over the faces and slices of the window. -/
def multiplierNorm (f : W.J × Space → ℝ) : ℝ≥0∞ :=
  (⨆ H : Face D W, H.norm 2 (H.screen f)) + ⨆ r, D.norm W 2 (gradLen (D.setting W) f) r

/-- The multiplier condition on the window at `β ≥ 0`. -/
structure Multiplier (β : ℝ) : Prop where
  nonneg : 0 ≤ β
  bound : ∀ (α γ : Fin 4) (f : W.J × Space → ℝ), Test A f →
    D.total W 2 (D.contraction W α γ f) ≤ ENNReal.ofReal β * D.multiplierNorm W f

end Data
end Curvature.ProductSlab
