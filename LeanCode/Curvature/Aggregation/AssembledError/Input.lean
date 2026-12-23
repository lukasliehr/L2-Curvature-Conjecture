import Curvature.Aggregation.AssembledError.ClassicalMoment
import Curvature.Aggregation.AssembledError.CoareaObserver
import Curvature.Aggregation.PhaseTransport.Kernel
import Curvature.Optical.Lapse.FixedExterior.Operator

/-!
# The inputs for the error assembly at all frequencies

Definition `st:fm147-1:assembly-input`. The normal product `[0,S] × Σ` with its smooth phase is an
`OpticalSlab`, whose metric and phase have local smooth extensions through both caps and whose phase
satisfies `Tu = |∇u| > 0` at every angle. The equation `𝐠⁻¹(du,du) = 0` follows. With
`b = |∇u|⁻¹`, `N = -b∇u`, `c = □u` and `β = b - 1` the operator `T_{m,r} = A_{cβ^m N^{⊗r}}` is
`FixedExterior.operator` with the cutoff one. Its values are covariant tensors with the normal
lowered by the metric, which is an isometry independent of the angle, so that the observer length
`size` is the Hermitian length. The own norms use `dt dA_t` on the faces `{u(·,ω) = v}`, and dc is
measured in the observer norm of covectors.
-/

open Filter Manifold MeasureTheory Set IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Lapse.FixedExterior (operator)
open Optical.PhaseSlab (OpticalSlab size flatVolume face du_pair)
open Optical.Slab (SmoothParam product_iff)
open Optical.SlabCalculus (box)
open PhaseTransport (metric_invertible)
open Strichartz (spectralNorm)

section Phase

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere))

/-- A positive phase is jointly smooth through the caps. -/
theorem phase_param : SmoothParam (E × ChartPlane) J.carrier P.u :=
  product_iff.mpr fun χ hχ ξ hξ t ht x hx θ hθ =>
    P.smooth χ hχ ξ hξ t ht x hx θ ⟨hθ,mem_univ _⟩

/-- The equation `Tu = |∇u|` gives `𝐠⁻¹(du,du) = 0`. -/
theorem phase_eikonal : Eikonal D P.u := fun p hp θ => by
  have hd : diff J (P.phase θ) p = D.metric p (-(P.b p θ)⁻¹ • P.L p θ) :=
    ContinuousLinearMap.ext fun X => by
      rw [du_pair P hp (mem_univ θ),map_smul,smul_apply,smul_eq_mul,neg_mul]
  have hL : D.metric p (P.L p θ) (P.L p θ) = 0 := (P.laws hp (mem_univ θ)).LL
  change diffSquare D (P.phase θ) p = 0
  rw [diffSquare,hd,(metric_invertible hp).inverse_apply_self,map_smul,map_smul,smul_apply,hL,
    smul_zero,smul_zero]

end Phase

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] (Q : OpticalSlab S M)

/-- The coefficient `c = □u` at the angle ω. -/
def waveSymbol (p : ℝ × M) (θ : Sphere) : ℝ := box Q.slab (Q.phase.phase θ) p

/-- The spacetime differential `dc` at the fixed angle ω. -/
def waveDiff (p : ℝ × M) (θ : Sphere) : ℝ × Space →L[ℝ] ℝ :=
  diff (Time.Domain.closedInterval Q.pos) (fun q => waveSymbol Q q θ) p

variable (S) in
/-- The supremum of a length over the closed slab and all angles. -/
def supLength (F : ℝ × M → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ p ∈ Icc (0:ℝ) S ×ˢ (univ : Set M), ⨆ θ, F p θ

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The own norm of a length, the supremum over all angles and levels of the norms in
`L²(dt dA_t)` on the faces. -/
def ownLength (F : ℝ × M → Sphere → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ θ, ⨆ v : ℝ, eLpNorm (fun p => F p θ) 2 (face Q.phase v θ)

/-- Definition `st:fm147-1:assembly-input` with `κ = 1/64`. The fields `beta` and `coefficient` are
the bounds (1), and `moments` is the bound (2). The datum in (2) is square integrable and vanishes
almost everywhere off `1 ≤ λ ≤ L` for some finite `L ≥ 1`, which does not enter the bound. -/
structure FullFrequencyInput (K η : ℝ) : Prop where
  time_le : S ≤ 1
  lapse : ∀ t ∈ Icc 0 S, ∀ x, Q.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  eta : η ∈ Ioc (0:ℝ) (1/64)
  constant : 0 ≤ K
  beta : ∀ t ∈ Icc 0 S, ∀ x θ, |Q.phase.b (t,x) θ - 1| ≤ 1/64/2
  coefficient : supLength S (fun p θ => ‖waveSymbol Q p θ‖ₑ) +
    ownLength Q (fun p θ => ‖waveSymbol Q p θ‖ₑ) +
      ownLength Q (fun p θ => ‖size Q.slab p (one (waveDiff Q p θ))‖ₑ) ≤ ENNReal.ofReal (K * η)
  moments : ∀ m r : ℕ, r ≤ 1 → ∀ h : Space → ℂ, MemLp h 2 volume →
    (∃ L : ℝ, 1 ≤ L ∧ ∀ᵐ ξ, ξ ∉ {ξ : Space | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → h ξ = 0) →
      eLpNorm (fun p => size Q.slab p (operator Q.slab Q.phase.u (fun _ => 1) m r h p)) 2
        (flatVolume Q.slab) ≤ ENNReal.ofReal (2 * K * η * (1/64) ^ m) * spectralNorm h

namespace FullFrequencyInput

variable {Q} {K η : ℝ} (I : FullFrequencyInput Q K η) {t : ℝ}
include I

theorem product_nonneg : 0 ≤ K * η := mul_nonneg I.constant I.eta.1.le

theorem wave_le (ht : t ∈ Icc 0 S) (x : M) (θ : Sphere) : |waveSymbol Q (t,x) θ| ≤ K * η := by
  have h₁ : ‖waveSymbol Q (t,x) θ‖ₑ ≤ supLength S fun p θ => ‖waveSymbol Q p θ‖ₑ :=
    le_iSup₂_of_le (t,x) ⟨ht,mem_univ _⟩
      (le_iSup (fun θ => ‖waveSymbol Q (t,x) θ‖ₑ) θ)
  have h₂ := h₁.trans ((le_add_right (le_add_right le_rfl)).trans I.coefficient)
  rw [← ofReal_norm] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff I.product_nonneg).mp h₂

theorem own_le : ownLength Q (fun p θ => ‖waveSymbol Q p θ‖ₑ) ≤ ENNReal.ofReal (K * η) :=
  (le_add_right (le_add_left le_rfl)).trans I.coefficient

theorem own_diff_le : ownLength Q (fun p θ => ‖size Q.slab p (one (waveDiff Q p θ))‖ₑ) ≤
    ENNReal.ofReal (K * η) := (le_add_left le_rfl).trans I.coefficient

theorem b_le (ht : t ∈ Icc 0 S) (x : M) (θ : Sphere) : Q.phase.b (t,x) θ ≤ 1 + 1/64/2 := by
  linarith [(abs_le.mp (I.beta t ht x θ)).2]

end FullFrequencyInput

end Curvature.Aggregation.AssembledError
