import Curvature.Weighted.Elliptic.Source.Partition
import Curvature.Weighted.Elliptic.Measure

/-!
# Local square integrability and the scalar case

Remove the weight on each compact set by bounding its reciprocal
there. Transfer to any compatible chart on a compact subset of
its image, with the comparison constant for exactly that subset.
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
    (A : AtlasData hg) (γ : ℝ) {u : M → ℝ}

theorem compact_finite (h : eLpNorm (A.physical γ u) 2 A.μ < ⊤)
    {K : Set M} (hK : IsCompact K) : eLpNorm u 2 (A.μ.restrict K) < ⊤ := by
  let v (p : M) := A.w p ^ (-γ-3/2)
  have hc : Continuous v := A.w_smooth.continuous.rpow_const (fun p => Or.inl (A.w_pos p).ne')
  have hp (p) : 0 < v p := Real.rpow_pos_of_pos (A.w_pos p) _
  have hi := hc.inv₀ (fun p => (hp p).ne')
  obtain ⟨C,hC⟩ := hK.bddAbove_image hi.continuousOn
  have he : ∀ᵐ p ∂A.μ.restrict K, ‖u p‖ ≤ C * ‖A.physical γ u p‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC ⟨p,hx,rfl⟩) (norm_nonneg _))
    change ‖u p‖ ≤ (v p)⁻¹ * ‖v p * u p‖
    rw [norm_mul,Real.norm_of_nonneg (hp p).le,inv_mul_cancel_left₀ (hp p).ne']
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt h))

theorem compact_pull {c : OpenPartialHomeomorph M X} (hc : c ∈ maximalAtlas I ∞ M)
    (h : eLpNorm (A.physical γ u) 2 A.μ < ⊤)
    {K : Set X} (hs : K ⊆ c.target) (hK : IsCompact K) :
    eLpNorm (u ∘ c.symm) 2 (volume.restrict K) < ⊤ := by
  have hk := hK.image_of_continuousOn (c.continuousOn_symm.mono hs)
  have hu : c.symm '' K ⊆ c.source := image_subset_iff.mpr fun _ hx => c.map_target (hs hx)
  obtain ⟨Λ,hΛ⟩ := Green.Comparison.of_compact hg hc hk hu
  have he := (hΛ.scalar hg hc hk.measurableSet.nullMeasurableSet u 2).2
  have hi : c '' (c.symm '' K) = K := c.image_symm_image_of_subset_target hs
  rw [hi] at he
  exact he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (A.compact_finite γ h hk))

theorem scalar_finite (hu : AEStronglyMeasurable u A.μ) :
    A.scalarNorm 0 γ u < ⊤ ↔ eLpNorm (A.physical γ u) 2 A.μ < ⊤ := by
  obtain ⟨C,_,hc,h⟩ := A.scalar_comparison γ
  exact Ratio.finite (h hu) hc

theorem scalar_local (hu : AEStronglyMeasurable u A.μ) (h : A.scalarNorm 0 γ u < ⊤) :
    LocalScalar 0 u := by
  intro c hc
  rw [localSobolev_zero]
  intro K hs hK
  exact ⟨(chart_measurable hg hc hu).mono_measure (Measure.restrict_mono_set _ hs),
    A.compact_pull γ hc ((A.scalar_finite γ hu).mp h) hs hK⟩

theorem scalar_mem_iff (hu : AEStronglyMeasurable u A.μ) :
    A.MemScalar 0 γ u ↔ MemLp (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ :=
  ⟨fun h => ⟨A.physical_measurable γ hu,(A.scalar_finite γ hu).mp h.2⟩,fun h => by
    have hh := (A.scalar_finite γ hu).mpr h.2
    exact ⟨A.scalar_local γ hu hh,hh⟩⟩

theorem scalar_zero (u : M → ℝ) :
    A.MemScalar 0 γ u ↔ MemLp (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ := by
  constructor
  · intro h
    exact (A.scalar_mem_iff γ (h.1.measurable hg)).mp h
  · intro h
    have hc : Continuous (fun p => A.w p ^ (-γ-3/2)) :=
      A.w_smooth.continuous.rpow_const (fun p => Or.inl (A.w_pos p).ne')
    have hp (p) : 0 < A.w p ^ (-γ-3/2) := Real.rpow_pos_of_pos (A.w_pos p) _
    have hu : AEStronglyMeasurable u A.μ := by
      refine ((hc.inv₀ (fun p => (hp p).ne')).aestronglyMeasurable.mul h.1).congr ?_
      exact .of_forall fun p => inv_mul_cancel_left₀ (hp p).ne' _
    exact (A.scalar_mem_iff γ hu).mpr h

theorem central_source (u : M → ℝ) : A.MemY (-1/2) u ↔ A.CentralY u := by
  unfold MemY CentralY
  rw [A.scalar_zero]
  norm_num

end Curvature.Weighted.Elliptic.AtlasData
