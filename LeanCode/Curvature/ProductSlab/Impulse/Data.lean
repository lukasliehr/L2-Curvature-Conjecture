import Curvature.ProductSlab.Completed.ForcingCurves
import Curvature.ProductSlab.Impulse.CapInverse
import Curvature.ProductSlab.Impulse.CutIntegral
import Curvature.ProductSlab.Impulse.HalfWave

/-!
# Graph data for the fixed-phase impulse construction

Definition `st:fm161-2:impulse-data`. The data over a slab consist of cap and source norms, a
Banach space of spectral pairs with a dense smooth core, the extension of the paired half-wave to
all of it with paths in the graph space and residuals in the source space, and the comparison
operators at the caps. The position is a linear map into distributions. The paths and residuals
are given as functions of the coefficient, and their linearity is a consequence.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
open scoped Curvature.Sobolev.Homogeneous

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Strichartz (Coefficients)
open Wave.Normal

/-- The norm `‖λh‖_{L²(dξ)}` of a spectral pair, with the Euclidean norm in the two components. -/
def spectralWeight (c : Coefficients) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Space => ‖ξ‖ • WithLp.toLp 2 (c ξ)) 2 volume

/-- The operator norm `‖T‖_{p→X}` of a map from the space with the seminorm p. -/
def capOpNorm {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (p : Seminorm ℂ E) (T : E →L[ℂ] X) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ y, ‖T y‖ ≤ c * p y}

/-- The spectral core inside a space of coefficients: the classes of smooth annular pairs. -/
def spectralCore {X : Type*} (r : X → Coefficients) : Set X :=
  {h | ∃ f, SmoothPair f ∧ r h =ᵐ[volume] f}

/-- Graph data for the impulse construction over the slab G, with graph parameter η, on the
separable Banach space X of spectral pairs. -/
structure Data {S Λ : ℝ} (G : Slab S Λ) (η : Ioc (0:ℝ) 1) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] where
  /-- The cap norms `|·|_t` on the graph space, with the equivalence factor M. -/
  cap : Icc (0:ℝ) S → Seminorm ℂ (Graph η)
  M : ℝ
  one_le_M : 1 ≤ M
  cap_norm : ∀ t, CapNorm (cap t) M
  /-- The source norm, equivalent to the Bochner norm and contracted by the cuts. -/
  src : Seminorm ℂ (HomForcing 0 S)
  Q : ℝ
  one_le_Q : 1 ≤ Q
  src_norm : CapNorm src Q
  src_cut : ∀ s F, src (masked ℂ id s F) ≤ src F
  /-- The realization of X by classes of spectral pairs. -/
  spectral : X →ₗ[ℂ] Coefficients
  spectral_injective : Function.Injective spectral
  dominated : ∀ h, spectralWeight (spectral h) ≤ ENNReal.ofReal ‖h‖
  A₀ : X ≃L[ℂ] Graph η
  core_mem : ∀ f, SmoothPair f → ∃ h, spectral h =ᵐ[volume] f
  core_dense : Dense (spectralCore spectral)
  /-- The position Ph as a distribution on the open slab. -/
  P : X →ₗ[ℂ] 𝓓'(openStrip 0 S, ℂ)
  /-- The continuous path `(Ph,TPh)` and the residual `Rh = □Ph`. -/
  path : X → C(Icc (0:ℝ) S, Graph η)
  source : X → HomForcing 0 S
  position : ∀ h, P h = stripDist 0 S (graphPosition G.lt.le (path h))
  velocity : ∀ h, (∂_{direction (d := 3) 0} (P h) : 𝓓'(openStrip 0 S, ℂ)) =
    stripDist 0 S fun t x => G.n (t,x) • graphVelocity G.lt.le (path h) t x
  residual : ∀ h, G.box strip_sub (P h) = stripDist 0 S fun t => (source h t).value
  initial : ∀ h, path h ⟨0,le_rfl,G.lt.le⟩ = A₀ h
  /-- On the core the pair and the residual are the classical ones of the smooth half-wave. -/
  core_path : ∀ h f, SmoothPair f → spectral h =ᵐ[volume] f → ∀ t : Icc (0:ℝ) S,
    (path h t).position.value =ᵐ[volume] (fun x => halfWave G.u f (t,x)) ∧
      (path h t).velocity.value =ᵐ[volume] fun x => G.vel (halfWave G.u f) (t,x)
  core_source : ∀ h f, SmoothPair f → spectral h =ᵐ[volume] f → ∀ᵐ t ∂stripTime 0 S,
    (source h t).value =ᵐ[volume] fun x => G.wave (halfWave G.u f) (t,x)
  C_R : ℝ
  C_R_nonneg : 0 ≤ C_R
  source_le : ∀ h, src (source h) ≤ C_R * η * (spectralWeight (spectral h)).toReal
  M_A : ℝ
  M_A_nonneg : 0 ≤ M_A
  path_le : ∀ s h, cap s (path h s) ≤ M_A * ‖h‖
  C_U : ℝ
  one_le_C_U : 1 ≤ C_U
  /-- The comparison operators `B_s`. -/
  B : Icc (0:ℝ) S → Graph η ≃L[ℂ] X
  B_le : ∀ s y, ‖B s y‖ ≤
    capOpNorm (cap ⟨0,le_rfl,G.lt.le⟩) (A₀.symm : Graph η →L[ℂ] X) * C_U * cap s y
  B_close : ∀ s y, cap s (path (B s y) s - y) ≤ 1 / 2 * cap s y

end Curvature.ProductSlab.Impulse
