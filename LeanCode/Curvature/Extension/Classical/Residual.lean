import Curvature.Extension.Classical.Residual.Derivative
import Curvature.Extension.Classical.Residual.Trace
import Curvature.Extension.Classical.Low.Bounds
import Curvature.Extension.Classical.Translation
import Curvature.Extension.Classical.Sign

/-!
# Smoothness and first variation of the low-order constraint map

Part 8, Lemma 42.5 (`st:classical-extension:map`, lines 408–551).
The same ball, sequence of derivative bounds and enhanced source
estimate apply to all inputs. The change of sign and translations
are identities of the actual Hilbert classes.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Residual

open Hilbert.ImplicitBall Selection

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

theorem representative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : A E) :
    ∃! g : X → E, Continuous g ∧ g =ᵐ[volume] u.repr ∧
      ∀ x, p x ^ (1 / 2 : ℝ) * ‖g x‖ ≤ supConstant * ‖u‖ :=
  ⟨u.representative, ⟨u.continuous_representative, u.representative_ae, A_bound u⟩,
    fun _ h => (u.representative_unique h.1 h.2.1).symm⟩

/-- All conclusions use the same maps on the same open ball. -/
structure Bounds (C : ℝ) (M : ℕ → ℝ) : Prop where
  positive : 0 < τ
  small : τ ≤ 1
  sup : 1 ≤ supConstant
  constants : ∀ i, 1 ≤ M i
  joined : MapBounds J τ M
  constraints : MapBounds Phi τ M
  residual : MapBounds F τ M
  metric_bounds : ∀ y ∈ ball (0 : Input) τ, Elliptic (metricField y.fst y.snd)
  defined : ∀ y ∈ ball (0 : Input) τ, PhiDomain y.fst y.snd
  first_variation : Dx Phi (0 : Correction) (0 : P) = L0
  cancellation : Dx F (0 : Correction) (0 : P) = 0
  translations : ∀ y ∈ ball (0 : Input) τ, ∀ a : X, translateInput a y ∈ ball (0 : Input) τ →
    J (translateInput a y) = translateP a (J y) ∧
    Phi (translateInput a y) = Radial.translateY a (Phi y) ∧
    F (translateInput a y) = Radial.translateY a (F y)
  signs : ∀ y ∈ ball (0 : Input) τ,
    signInput y ∈ ball (0 : Input) τ ∧
    J (signInput y) = signP (J y) ∧
    Phi (signInput y) = signY (Phi y) ∧
    F (signInput y) = signY (F y)
  enhanced : ∀ z ∈ ball (0 : Correction) τ,
    ‖N z‖ ≤ C * ‖z‖ ^ 2 ∧ zPlusNorm (NRaw z) ≤ ENNReal.ofReal (C * ‖z‖ ^ 2)

theorem constraint_map : ∃ (C : ℝ) (M : ℕ → ℝ), 0 ≤ C ∧ Bounds C M := by
  obtain ⟨C, hC, hC'⟩ := N_quadratic
  obtain ⟨M, hM, hJ, hP, hF⟩ := common_bounds
  exact ⟨C, M, hC, {
    positive := τ_pos
    small := τ_bounds.1.trans (by norm_num)
    sup := supConstant_ge_one
    constants := hM
    joined := hJ
    constraints := hP
    residual := hF
    metric_bounds := fun _ hy => elliptic hy
    defined := fun _ hy => domain hy
    first_variation := Dx_Phi_zero
    cancellation := Dx_F_zero
    translations := fun _ hy _ ht => ⟨J_translate hy ht, Phi_translate hy ht, F_translate hy ht⟩
    signs := fun _ hy => ⟨signInput_mem.mpr hy, J_sign hy, Phi_sign hy, F_sign hy⟩
    enhanced := hC' }⟩

end Curvature.Extension.Classical.Residual
