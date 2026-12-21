import Curvature.Weighted.Elliptic.Connection.Bounds

/-!
# Connection bounds in all the fixed charts

Lemma 16.21 (`st:fe016-1:connection`). The fixed cutoff gives
one absolute constant on every end above twice its radius. For an
inner radius use a different cutoff depending only on the ratio of
the radii. The pointwise core bound is `AtlasData.core_symbols`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Harmonic (metricMatrix)
open Harmonic.Buffered (symbols)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne)

theorem weighted_connection :
    (⨆ x ∈ exterior (2*A.R₀), ‖powWeight (1/2) (A.excess i) x‖ₑ) +
      eLpNorm (powWeight (1/2) (symbols (metricMatrix (A.ends i) g))) 3
        (vol (exterior (2*A.R₀))) ≤ connectionCost * ENNReal.ofReal A.Λ * A.Qg := by
  simpa only [mul_comm A.R₀,connectionCost] using A.end_profile i Far.standard

theorem connection :
    (⨆ x ∈ exterior (2*A.R₀), ‖A.excess i x‖ₑ) +
      eLpNorm (symbols (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*A.R₀))) ≤
        connectionCost * ENNReal.ofReal A.Λ * A.Qg := by
  refine le_trans (add_le_add ?_ ?_) (A.weighted_connection i)
  · refine iSup₂_le fun x hx => le_iSup_of_le x (le_iSup_of_le hx ?_)
    rw [← ofReal_norm,← ofReal_norm,powWeight_norm]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (weight_ge_one _) (by norm_num)))
  · apply eLpNorm_mono
    intro x
    rw [powWeight_norm]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (weight_ge_one _) (by norm_num))

theorem end_symbols :
    eLpNorm (symbols (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*A.R₀))) ≤
      connectionCost * ENNReal.ofReal A.Λ * A.Qg :=
  le_add_self.trans (A.connection i)

theorem end_inside {r : ℝ} (hr : A.R₀ < r) (ht : r < 2*A.R₀) :
    eLpNorm (symbols (metricMatrix (A.ends i) g)) 3 (vol (exterior r)) ≤
      insideCost A.R₀ r * ENNReal.ofReal A.Λ * A.Qg := by
  have he := A.end_profile i (Far.adjustable A.radius hr ht)
  rw [mul_div_cancel₀ _ A.radius_pos.ne'] at he
  refine le_trans ?_ (le_add_self.trans he)
  apply eLpNorm_mono
  intro x
  rw [powWeight_norm]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_rpow (weight_ge_one _) (by norm_num))

end Curvature.Weighted.Elliptic.AtlasData
