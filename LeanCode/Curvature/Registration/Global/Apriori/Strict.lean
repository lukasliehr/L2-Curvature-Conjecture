import Curvature.Registration.Global.Improvement

/-!
# Strict improvement at an included time

For `st:global-maximal:a-priori`, the curvature threshold has strict
slack and the volume threshold has a positive factor of two. Work in
real values using only quantities proved finite.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global.Scales

open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales.{u,v,w,z,a,b} s cStar Cext M η)

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)


theorem provisional_of_real (hfin : ∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤)
    (hK : 0 ≤ K) (hv : 0 < v₀) {b : J}
    (hh : ∀ u ∈ Icc (⟨0,J.zero⟩ : J) b,
      (d.curvatureSize u).toReal ≤ K ∧ v₀ ≤ (d.radius u).toReal) :
    d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b) := by
  refine ⟨hK,hv,fun u hu => ?_⟩
  rw [← ENNReal.toReal_le_toReal (hfin u).1.ne ENNReal.ofReal_ne_top,
    ← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hfin u).2.ne,
    ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal hv.le]
  exact hh u hu

theorem strict_comparisons (hfin : ∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤)
    (hv : 0 < v₀) (hsmall : 2*S.CR*(d.curvatureSize ⟨0,J.zero⟩).toReal < K)
    (hlarge : v₀ ≤ (volumeRadius D.metric 1).toReal / (2*S.CV))
    {b : J} (hc : d.curvatureSize b ≤ ENNReal.ofReal S.CR * d.curvatureSize ⟨0,J.zero⟩)
    (hr : ENNReal.ofReal S.CV⁻¹ * volumeRadius D.metric 1 ≤ d.radius b) :
    (d.curvatureSize b).toReal < K ∧ v₀ < (d.radius b).toReal := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hfin ⟨0,J.zero⟩).1.ne) hc
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal S.CR_pos.le] at hh
  have ht := ENNReal.toReal_mono (hfin b).2.ne hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr S.CV_pos).le,← div_eq_inv_mul] at ht
  have hp := S.CV_pos
  rw [le_div_iff₀ (by positivity)] at hlarge
  refine ⟨?_,lt_of_lt_of_le ((lt_div_iff₀ hp).mpr ?_) ht⟩
  · linarith only [hh,hsmall,mul_nonneg S.CR_pos.le
      (ENNReal.toReal_nonneg (a := d.curvatureSize ⟨0,J.zero⟩))]
  · linarith only [hlarge,mul_pos hv hp]

theorem initial_comparisons (hfin : ∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤)
    (hv : 0 < v₀) (hsmall : 2*S.CR*(d.curvatureSize ⟨0,J.zero⟩).toReal < K)
    (hlarge : v₀ ≤ (volumeRadius D.metric 1).toReal / (2*S.CV)) :
    (d.curvatureSize ⟨0,J.zero⟩).toReal ≤ K ∧ v₀ ≤ (d.radius ⟨0,J.zero⟩).toReal := by
  have hc : d.curvatureSize ⟨0,J.zero⟩ ≤ ENNReal.ofReal S.CR * d.curvatureSize ⟨0,J.zero⟩ :=
    le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr S.CR_ge)
  have hr : ENNReal.ofReal S.CV⁻¹ * volumeRadius D.metric 1 ≤ d.radius ⟨0,J.zero⟩ := by
    rw [d.initial_radius]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ S.CV_ge))
  have hs := S.strict_comparisons d hfin hv hsmall hlarge hc hr
  exact ⟨hs.1.le,hs.2.le⟩

end Curvature.Registration.Global.Scales
