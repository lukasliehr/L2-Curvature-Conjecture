import Curvature.Aggregation.CapInputs.GeometryClaims
import Curvature.Aggregation.GeometricRows.Adjoint

/-!
# Compact input for the spatial adjoint

Lemma `st:fd144-1:compact-adjoint` for a datum of Definition `st:fm144-1:geometry-cap-input`. On the
product of the two closed caps `h ≥ |q| ≥ θ₀²/(8K²)`, so the inverse factors of the coefficient are
smooth on the whole slab. The symbol `B = iaFff'/λ'` and every row of `𝕮` are absolutely integrable
against the Gram weights and `𝒢[B] = 𝒢[𝕮]`. Bounded Borel products on the compact cutoff cylinder
have integrable length against the absolute Gram weights, also on every slice, and the integrals of
one cap converge absolutely for every rank and radial index.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open GeometricRows (CompactAdjoint)
open OrientedGram (BorelMultiplier CapWeights capPairs)
open Slab (side)

variable {S Kg : ℝ} {G : ChartedSlab S Kg}

namespace ScalarPair

variable {κ : PairConstants} (P : ScalarPair κ G)

/-- The weights of a cap pair in the form for general annular caps. -/
theorem cap_weights : CapWeights P.spectral.Λ P.δ (P.ν 0) (P.ν 1) (P.η 0) (P.η 1) P.spectral.v where
  scale := Λ_pos _
  datum := ⟨P.spectral.borel,P.spectral.annular,P.spectral.square⟩
  borel := (P.cap 0).borel_η
  borel' := (P.cap 1).borel_η
  range := (P.cap 0).mem_η
  range' := (P.cap 1).mem_η
  off θ h := (P.cap 0).off_cap θ fun h' => (not_le.mpr h) (P.mem_B.mp h')
  off' θ h := (P.cap 1).off_cap θ fun h' => (not_le.mpr h) (P.mem_B.mp h')

/-- The product of the closed annular caps in both notations. -/
theorem mem_pairs {z : Space × Space} : z ∈ capPairs P.spectral.Λ P.δ (P.ν 0) (P.ν 1) ↔
    z ∈ P.annularCap 0 ×ˢ P.annularCap 1 :=
  and_congr (and_congr Iff.rfl P.mem_B.symm) (and_congr Iff.rfl P.mem_B.symm)

end ScalarPair

namespace GeometryPair

variable {κ : GeometryConstants} (P : GeometryPair κ G)

/-- On the product of the closed caps `h ≥ |q| ≥ θ₀²/(8K²) > 0`. -/
theorem cap_gap {q : Event} (hq : q.1 ∈ Icc 0 S) {θ θ' : Sphere} (hθ : θ ∈ P.B 0)
    (hθ' : θ' ∈ P.B 1) :
    0 < P.gap ^ 2 / (8 * κ.K ^ 2) ∧
      P.gap ^ 2 / (8 * κ.K ^ 2) ≤ |Canonical.q G.phase q θ θ'| ∧
      |Canonical.q G.phase q θ θ'| ≤ Canonical.sinSq G.phase q θ θ' := by
  have hK := zero_lt_one.trans_le κ.one_le_K
  have hg := P.gap_pos
  obtain ⟨h₁,h₂,-⟩ := Canonical.angle_scalars G.phase (p := q) hq (mem_univ θ) (mem_univ θ')
  have hs := P.sign q hq θ hθ θ' hθ'
  have hc := (P.chord q hq θ (.inl hθ) θ' (.inr hθ')).1
  have hr := P.cap_ratio
  have h₃ : 2 * P.δ ≤ P.gap / 2 := by
    have h := hr.1.trans_le hr.2
    rw [div_le_iff₀ hg] at h
    linarith
  have h₄ : P.gap ≤ ‖θ.val - θ'.val‖ + 2 * P.δ := by
    have a₁ := P.mem_B.mp hθ
    have a₂ := P.mem_B.mp hθ'
    have h : ((P.ν 0).val - (P.ν 1).val : Space) =
        (θ.val - θ'.val) - (θ.val - (P.ν 0).val) + (θ'.val - (P.ν 1).val) := by abel
    have h' : P.gap = ‖((P.ν 0).val - (P.ν 1).val : Space)‖ := rfl
    rw [h',h]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    linarith
  have h₅ : P.gap / (2 * κ.K) ≤ Canonical.gap G.phase q θ θ' := by
    refine le_trans ?_ hc
    rw [div_le_iff₀ (by positivity),inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ hK]
    nlinarith
  have h₆ : (P.gap / (2 * κ.K)) ^ 2 ≤ Canonical.gap G.phase q θ θ' ^ 2 :=
    pow_le_pow_left₀ (by positivity) h₅ 2
  have h₇ : (P.gap / (2 * κ.K)) ^ 2 = 2 * (P.gap ^ 2 / (8 * κ.K ^ 2)) := by
    field_simp
    ring
  have h₈ : 0 < P.gap ^ 2 / (8 * κ.K ^ 2) := by positivity
  have h₉ : Canonical.q G.phase q θ θ' ≤ 0 := by
    rw [h₁]
    nlinarith [sq_nonneg (Canonical.gap G.phase q θ θ')]
  refine ⟨h₈,?_,?_⟩
  · rw [abs_of_nonpos h₉,h₁]
    linarith
  · rw [abs_of_nonpos h₉,h₂]
    nlinarith

/-- The compact cylinder of the cutoff. -/
def ball : Set Space := closedBall 0 (2 * P.symbol.R)

theorem ball_compact : IsCompact P.ball := isCompact_closedBall _ _

/-- The scalars vanish off the cylinder. -/
theorem scalar_off {q : Event} (hq : q.2 ∉ P.ball) (θ : Sphere) : P.symbol.f q θ = 0 := by
  refine P.symbol.f_zero ?_ θ
  rw [ball,mem_closedBall_zero_iff,not_le] at hq
  exact hq.le

/-- **Lemma `st:fd144-1:compact-adjoint`.** -/
theorem compact_adjoint :
    CompactAdjoint G.phase (P.η 0) (P.η 1) P.spectral.v P.symbol.f P.symbol.f ∧
    P.pairing G.dV (GeometricRows.inputSymbol G.phase P.symbol.f P.symbol.f) =
      P.pairing G.dV (GeometricRows.coefficientSymbol G.phase P.symbol.f P.symbol.f) ∧
    (∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1,
      P.gap ^ 2 / (8 * κ.K ^ 2) ≤ |Canonical.q G.phase q θ θ'| ∧
        |Canonical.q G.phase q θ θ'| ≤ Canonical.sinSq G.phase q θ θ') ∧
    (∫⁻ ξ, ‖P.spectral.v ξ‖ₑ ≤
        volume (Spectral.annulus P.spectral.Λ) ^ (1/2 : ℝ) * eLpNorm P.spectral.v 2 volume ∧
      volume (Spectral.annulus P.spectral.Λ) ^ (1/2 : ℝ) * eLpNorm P.spectral.v 2 volume < ⊤) := by
  have w := P.cap_weights
  have h := GeometricRows.compact_adjoint (P := G.phase) w P.ball_compact P.symbol.f_joint
    P.symbol.f_joint (fun q _ hq θ => P.scalar_off hq θ) fun q hq z hz => by
      obtain ⟨h₁,h₂⟩ := P.mem_pairs.mp hz
      obtain ⟨g₁,g₂,g₃⟩ := P.cap_gap hq.1 h₁.2 h₂.2
      exact ⟨⟨hq.1,mem_univ _⟩,g₁.trans_le (g₂.trans g₃)⟩
  exact ⟨h,h.adjoint,fun q hq θ hθ θ' hθ' => (P.cap_gap hq hθ hθ').2,GeometricRows.mass_bound w⟩

/-- Bounded products on the cylinder have integrable length against the absolute Gram weights, on
the slab and on every slice. -/
theorem compact_product {C : ℝ≥0} {M : Event → Space × Space → ℝ≥0∞}
    (hM : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1,
      M q z ≤ P.ball.indicator (fun _ => (C : ℝ≥0∞)) q.2) :
    ∫⁻ p : Event × (Space × Space), ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ *
        M p.1 p.2 ∂G.dV.prod volume < ⊤ ∧
      ∀ t ∈ Icc 0 S, ∫⁻ p : Space × (Space × Space),
        ‖pairWeight (P.η 0) (P.η 1) P.spectral.v p.2‖ₑ * M (t,p.1) p.2
          ∂(PhaseSlab.sliceVolume G.slab t).prod volume < ⊤ :=
  GeometricRows.physical_product (D := G.slab) P.cap_weights P.ball_compact
    fun q hq z hz => hM q hq.1 z (P.mem_pairs.mp hz)

/-- The pairing of a bounded Borel symbol on the cylinder converges absolutely on the slab and on
every slice. -/
theorem compact_borel {C : ℝ≥0} {B : Event → Space × Space → ℂ}
    (hB : Measurable ((side (Icc 0 S) Space ×ˢ (P.annularCap 0 ×ˢ P.annularCap 1)).restrict
      fun p : Event × (Space × Space) => B p.1 p.2))
    (hM : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ z ∈ P.annularCap 0 ×ˢ P.annularCap 1,
      ‖B q z‖ₑ ≤ P.ball.indicator (fun _ => (C : ℝ≥0∞)) q.2) :
    Integrable (fun p : Event × (Space × Space) =>
        pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v B p.1 p.2) (G.dV.prod volume) ∧
      ∀ t ∈ Icc 0 S, Integrable (fun p : Space × (Space × Space) =>
        pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v B (t,p.1) p.2)
          ((PhaseSlab.sliceVolume G.slab t).prod volume) := by
  have e : capPairs P.spectral.Λ P.δ (P.ν 0) (P.ν 1) = P.annularCap 0 ×ˢ P.annularCap 1 :=
    Set.ext fun z => P.mem_pairs
  have hB' : BorelMultiplier S (capPairs P.spectral.Λ P.δ (P.ν 0) (P.ν 1)) B := by
    rw [e]
    exact hB
  exact GeometricRows.borel_product (D := G.slab) (P := G.phase) P.cap_weights P.ball_compact hB'
    fun q hq z hz => hM q hq.1 z (P.mem_pairs.mp hz)

end GeometryPair

end Curvature.Aggregation.CapInputs
