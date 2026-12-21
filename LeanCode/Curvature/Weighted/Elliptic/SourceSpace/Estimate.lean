import Curvature.Weighted.Elliptic.SourceSpace.Central

/-!
# Comparing the central source to the weaker sources

The physical weight at order δ is w^(1/2−δ). Since the original
weight is at least one, δ ≥ −1/2 bounds the physical factor by w.
Transfer back to the partition norm with the scalar comparison.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {δ : ℝ} (hd : -1/2 ≤ δ) {u : M → ℝ}

include hd in
theorem physical_le_central (u : M → ℝ) :
    eLpNorm (A.physical (δ-2) u) 2 A.μ ≤ eLpNorm (fun p => A.w p * u p) 2 A.μ := by
  apply eLpNorm_mono
  intro p
  have hw := A.w_pos p
  rw [physical,norm_mul,norm_mul,Real.norm_of_nonneg hw.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (A.w_one p) (by linarith : -(δ-2)-3/2 ≤ 1)).trans_eq
      (Real.rpow_one _)) (norm_nonneg _)

include hd in
theorem central_to_y (h : A.CentralY u) : A.MemY δ u := by
  have hm := A.physical_measurable (δ-2) h.2.1
  exact ⟨(A.scalar_zero (δ-2) u).mpr
    ⟨hm,(A.physical_le_central hd u).trans_lt h.1.2⟩,h.2⟩

include hd in
theorem y_bound : ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {u : M → ℝ}, A.CentralY u →
    A.yNorm δ u ≤ C * A.centralYNorm u := by
  obtain ⟨C,hC,hc,h⟩ := A.scalar_comparison (δ-2)
  refine ⟨C,hC,hc,fun {u} hu => ?_⟩
  rw [centralYNorm,yNorm,mul_add]
  exact add_le_add ((h hu.2.1).1.trans (mul_le_mul_right (A.physical_le_central hd u) _))
    (le_mul_of_one_le_left zero_le hC)

end Curvature.Weighted.Elliptic.AtlasData
