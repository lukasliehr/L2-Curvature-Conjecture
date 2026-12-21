import Curvature.Weighted.Elliptic.Critical.Compact.Geometry
import Curvature.Weighted.Elliptic.Fourier
import Curvature.Weighted.Conventions

/-!
# Ordered weak derivatives restricted to a compact set

For `sc:weighted-elliptic:scalar-critical` use the same local
derivatives before and after integrating over the compact set.
The ordered sum contains each multi-index at least once.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace Recovery

open Extension.Classical (Word toIndex sum_word_bounds)

variable {U : Region} {s : ℕ} {u : X → ℝ} {K : Set X}

private theorem restricted_sq {E : Type*} [NormedAddCommGroup E] (u : X → E) (K : Set X) :
    eLpNorm u 2 (volume.restrict K)^2 = ∫⁻ x in K, ‖u x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := volume.restrict K)
    (p := 2) two_ne_zero

theorem words_sq (hu : LocalSobolev U s u) (hs : K ⊆ U) (hc : IsCompact K) :
    size U s K u ^ 2 = ∑ σ : Word s,
      eLpNorm (derivative U (toIndex σ).val u) 2 (volume.restrict K) ^ 2 := by
  rw [size_sq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm (σ : StringIndex j.val) :
      AEMeasurable (fun x => ‖derivative U (toIndex (m := s) ⟨j,σ⟩).val u x‖ₑ^2)
        (volume.restrict K) :=
    (hu.derivative_local (toIndex (m := s) ⟨j,σ⟩) K hs hc).1.enorm.pow_const _
  simp only [restricted_sq]
  rw [← lintegral_finsetSum' _ (fun σ _ => hm σ)]
  refine lintegral_congr fun x => ?_
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),ordered_norm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rfl

theorem partial_sq (hu : LocalSobolev U s u) (hs : K ⊆ U) (hc : IsCompact K) :
    (∑ a : JetIndex s, eLpNorm (derivative U a.val u) 2 (volume.restrict K)^2) ≤
      size U s K u ^ 2 := by
  rw [words_sq hu hs hc]
  exact (sum_word_bounds (fun a : JetIndex s =>
    eLpNorm (derivative U a.val u) 2 (volume.restrict K)^2)).1

theorem partial_le (hu : LocalSobolev U s u) (hs : K ⊆ U) (hc : IsCompact K)
    {α : Weighted.Index} (hα : degree α ≤ s) :
    eLpNorm (derivative U α u) 2 (volume.restrict K) ≤ size U s K u := by
  apply le_of_sq_eNorm
  have he := Finset.single_le_sum (f := fun a : JetIndex s =>
    eLpNorm (derivative U a.val u) 2 (volume.restrict K)^2) (fun _ _ => zero_le)
    (Finset.mem_univ (⟨α,mem_indices.mpr hα⟩ : JetIndex s))
  exact he.trans (partial_sq hu hs hc)

def wordFactor (s : ℕ) := (Fintype.card (Word s) : ℝ≥0∞) ^ (1/2:ℝ)

theorem wordFactor_finite (s : ℕ) : wordFactor s < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)

theorem size_of_partials (hu : LocalSobolev U s u) (hs : K ⊆ U) (hc : IsCompact K)
    {D : ℝ≥0∞} (h : ∀ a : JetIndex s, eLpNorm (derivative U a.val u) 2 (volume.restrict K) ≤ D) :
    size U s K u ≤ wordFactor s * D := by
  have he := square_sum_bound
    (fun σ : Word s => eLpNorm (derivative U (toIndex σ).val u) 2 (volume.restrict K))
      (fun σ => h (toIndex σ))
  rw [← words_sq hu hs hc,← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero] at he
  simpa only [wordFactor,one_div] using he

theorem core_compact (hu : LocalSobolev ⊤ 2 u) (hc : IsCompact K)
    (hz : ∀ x ∉ K, u x = 0) : coreSq 2 u ^ (1/2:ℝ) ≤ 4 * size ⊤ 2 K u := by
  let V : Region := ⟨Kᶜ,hc.isClosed.isOpen_compl⟩
  have he (a : JetIndex 2) : eLpNorm (derivative ⊤ a.val u) 2 volume =
      eLpNorm (derivative ⊤ a.val u) 2 (volume.restrict K) := by
    have hh := hu.vanish (V := V) le_top ((ae_restrict_mem V.isOpen.measurableSet).mono
      fun x hx => hz x hx) (mem_indices.mp a.property)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp hh] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h _).symm
    rw [indicator_of_notMem h]
    exact hx h
  apply le_of_sq_eNorm
  rw [← ENNReal.rpow_two,one_div,ENNReal.rpow_inv_rpow two_ne_zero,mul_pow,coreSq]
  refine le_trans ?_ (mul_le_mul_right (partial_sq hu (subset_univ K) hc) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [he]
  have hb := Sobolev.coefficient_le a.property
  norm_num at hb
  exact mul_le_mul_left (by norm_num; exact_mod_cast hb) _

end Recovery
end Curvature.Weighted.Elliptic
