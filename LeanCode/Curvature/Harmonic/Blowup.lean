import Curvature.Harmonic.Blowup.Selection
import Curvature.Harmonic.RicciScaling

/-!
# Rescaling around a selected interior point

Lemma 17.26 (`sc:harmonic:blowup-sequence`). The same scale is used
for the harmonic radius, intrinsic balls, Ricci size and volume. The
closed-ball control from point selection permits the outermost radius
ρ = L in both the compactness and volume statements.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic
open LimitNotation

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M]
    [IsManifold I ∞ M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {g : BilinearField I M}
    (hg : IsRiemannian I g) {p : M} {ε v : ℝ}

/-- Select a positive real scale and the full rescaled packet on the
given manifold. No chart realizing the harmonic supremum is needed. -/
theorem blowup_sequence (_hε : ε ∈ Ioo (0:ℝ) (1/10)) (_hv : 0 < v)
    (hk : IsCompact (closedBall hg p 2)) (hRic : ricciSize hg (hg.spatialBall p 2) ≤ 1)
    (hvol : Noncollapse hg p 1 v) (hp : radius hg ε p < 1)
    (hpos : ∀ y ∈ closedBall hg p 1, 0 < radius hg ε y) :
    ∃ (x : M) (s L : ℝ) (hs : 0 < s), x ∈ hg.spatialBall p 1 ∧
      s ≤ (radius hg ε p).toReal ∧ 1 / (2 * (radius hg ε p).toReal) ≤ L ∧ 0 < L ∧
      let h' := rescaled_metric hg hs
      radius h' ε x = 1 ∧
      (∀ y ∈ h'.spatialBall x L, ENNReal.ofReal (1/2:ℝ) ≤ radius h' ε y) ∧
      ricciSize h' (h'.spatialBall x L) ≤ ENNReal.ofReal (√s) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ L → IsCompact (closedBall h' x ρ) ∧
        ENNReal.ofReal (v * ρ^3) ≤ volumeMeasure h' (h'.spatialBall x ρ) := by
  obtain ⟨x,s,L,hx,hs,hsp,heq,hL,hL₀,hsize,hnear⟩ := Blowup.select_scale hg hk hp hpos
  have hsmall (y) (hy : hg.edist x y ≤ ENNReal.ofReal (s * L)) : y ∈ hg.spatialBall p 2 :=
    lt_of_lt_of_le (hnear y hy).1 (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ) ≤ 2))
  have hsub {ρ : ℝ} (hρ : ρ ≤ L) : hg.spatialBall x (s*ρ) ⊆ hg.spatialBall p 2 :=
    fun y hy => hsmall y (le_trans (le_of_lt hy)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρ hs.le)))
  refine ⟨x,s,L,hs,hx,hsp,hL,hL₀,?_,?_,?_,?_⟩
  · rw [radius_scale hg hs,heq,← ENNReal.ofReal_mul (inv_pos.mpr hs).le,
      inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one]
  · intro y hy
    rw [SpatialScaling.spatialBall_scale hg hs] at hy
    rw [radius_scale hg hs]
    refine le_trans ?_ (mul_le_mul_right (hnear y (le_of_lt hy)).2 _)
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← mul_div_assoc,
      inv_mul_cancel₀ hs.ne']
  · rw [SpatialScaling.spatialBall_scale hg hs, ricciSize_scale hg hs]
    exact mul_le_of_le_one_right zero_le ((ricciSize_mono hg (hsub le_rfl)).trans hRic)
  · intro ρ hρ hl
    have hρ' := mul_le_mul_of_nonneg_left hl hs.le
    constructor
    · rw [closedBall_scale hg hs]
      apply hk.of_isClosed_subset (closedBall_closed _ _ _)
      intro y hy
      exact ⟨by norm_num,le_of_lt (hsmall y (hy.2.trans (ENNReal.ofReal_le_ofReal hρ')))⟩
    · apply lower_volume_scale hg hs
      refine hvol.2.2 x (s*ρ) ⟨mul_pos hs hρ,by linarith⟩ ?_
      rw [mul_one]
      exact hsub hl

end Curvature.Harmonic
