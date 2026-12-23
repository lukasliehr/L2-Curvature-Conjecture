import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# Pointwise bounds on annuli and restriction in time

Lemma `st:fd152-1:annular-pointwise`: on an annulus of radius `μ` the operators `A_a` with a bounded
amplitude are bounded pointwise by the spectral `L²` norm. Lemma `st:fd152-1:time-restriction`: a
completed measurable set of times has a Borel version, and the norms over the corresponding part of
the slab do not depend on the choice, are monotone and vanish for null sets.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Real Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere)
open Harmonic (X)
open Restart.Completed.Annular (integrand phaseIntegral)
open Sobolev (Domain)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4

section Annulus

variable {μ : ℝ} {f : Domain 3 → ℂ}

theorem radialPower_norm (m : ℕ) (ξ : Domain 3) : ‖radialPower m f ξ‖ = ‖ξ‖ ^ m * ‖f ξ‖ := by
  rw [radialPower,norm_mul,norm_pow,Complex.norm_real,norm_norm]

variable (hμ : 0 < μ) (hf : MemLp f 2 volume)
    (hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → f ξ = 0) (m : ℕ)
include hs

theorem radialPower_le : ∀ᵐ ξ, ‖radialPower m f ξ‖ ≤ (2*μ) ^ m * ‖f ξ‖ := by
  filter_upwards [hs] with ξ hξ
  rw [radialPower_norm]
  by_cases hm : ‖ξ‖ ∈ Icc (μ/2) (2*μ)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm.2 m) (norm_nonneg _)
  · rw [hξ hm,norm_zero,mul_zero,mul_zero]

include hμ hf

/-- The powers of the frequency preserve the class, with the expected norm. -/
theorem radialPower_annular : Annular (radialPower m f) ∧
    spectralNorm (radialPower m f) ≤ ENNReal.ofReal ((2*μ) ^ m) * spectralNorm f := by
  have hm : Continuous fun ξ : Domain 3 => (‖ξ‖:ℂ) ^ m :=
    (Complex.continuous_ofReal.comp continuous_norm).pow m
  have hl := radialPower_le hs m
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hl 2
  refine ⟨⟨MemLp.of_le_mul hf (hm.aestronglyMeasurable.mul hf.1) hl,μ/2,2*μ,by positivity,
    by linarith,?_⟩,hb⟩
  filter_upwards [hs] with ξ hξ hn
  rw [radialPower,hξ hn,mul_zero]

/-- Lemma `st:fd152-1:annular-pointwise`, the pointwise bound. -/
theorem annular_pointwise {Y : Type*} {u : Y × Sphere → ℝ} {a : Y × Sphere → ℂ} {x : Y} {K : ℝ}
    (hK : ∀ θ, ‖a (x,θ)‖ ≤ K) : ‖phaseIntegral u a (radialPower m f) x‖ₑ ≤
      ENNReal.ofReal (K * 2 ^ m * (32 * π / 3) ^ (1/2:ℝ) * μ ^ ((m:ℝ) + 3/2)) *
        spectralNorm f := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK ⟨EuclideanSpace.single 0 1,by simp⟩)
  let D := closedBall (0 : Domain 3) (2*μ)
  have hv : volume D = ENNReal.ofReal (32 * π / 3 * μ ^ 3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h₁ : ‖phaseIntegral u a (radialPower m f) x‖ₑ ≤
      ENNReal.ofReal (K * (2*μ) ^ m) * eLpNorm f 1 volume := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [radialPower_le hs m] with ξ hξ
    rw [← ofReal_norm,← ofReal_norm (f ξ),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((integrand_norm_le hK ξ).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hξ hK₀
  have h₂ : eLpNorm f 1 volume ≤ eLpNorm f 2 volume * volume D ^ (1/2:ℝ) := by
    have he : eLpNorm f 1 volume = eLpNorm f 1 (volume.restrict D) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
      refine eLpNorm_congr_ae (hs.mono fun ξ hξ => ?_)
      by_cases hD : ξ ∈ D
      · exact (indicator_of_mem hD _).symm
      · rw [indicator_of_notMem hD]
        exact hξ fun hc => hD (mem_closedBall_zero_iff.mpr hc.2)
    have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict D)
      (one_le_two : (1:ℝ≥0∞) ≤ 2) hf.1.restrict
    rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
      show (1:ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num] at hc
    exact he.trans_le (hc.trans
      (mul_le_mul_left (eLpNorm_mono_measure f Measure.restrict_le_self) _))
  refine h₁.trans ((mul_le_mul_right h₂ _).trans_eq ?_)
  rw [hv,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),mul_comm (eLpNorm f 2 volume),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity),spectralNorm]
  congr 2
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast μ 3,← Real.rpow_mul hμ.le,
    Real.rpow_add hμ,Real.rpow_natCast,mul_pow,show ((3:ℕ):ℝ) * (1/2) = 3/2 by norm_num]
  ring

end Annulus

section Time

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup F] {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)

attribute [local instance] Atoms.FramedSlab.countable

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b₄" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- The clock pulls null sets of times back to null sets. -/
theorem clock_quasi : Measure.QuasiMeasurePreserving t h.slab.spaceVolume volume := by
  have ht : Measurable t := h.slab.clock_smooth.continuous.measurable
  refine ⟨ht,Measure.AbsolutelyContinuous.mk fun N hN hz => ?_⟩
  rw [Measure.map_apply ht hN]
  refine (h.slab.slab.null_iff b₄ b₃ _).mpr ?_
  rw [h.slab.slab.joint_apply b₃ (ht hN)]
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [ae_restrict_mem J.connected.measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hz)] with r hr hn
  rw [h.slab.slab.slice_apply b₃ ⟨r,hr⟩ (ht hN)]
  have he : inclusion J t ⟨r,hr⟩ ⁻¹' (t ⁻¹' N) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p hp => hn ((congrArg (· ∈ N) p.property).mp hp)
  rw [he,measure_empty]

/-- The norm of `L^p` on the part of the slab over the times `B`. -/
def windowNorm (B : Set ℝ) (p : ℝ≥0∞) (G : M → F) : ℝ≥0∞ :=
  eLpNorm G p (h.slab.spaceVolume.restrict (t ⁻¹' B))

/-- The norm of `L^q_t L^p` over the times `B`. -/
def windowMixed (B : Set ℝ) (q p : ℝ≥0∞) (G : M → F) : ℝ≥0∞ := h.mixedOn B q p fun x => ‖G x‖ₑ

/-- Sets of times which agree almost everywhere give the same norms. -/
theorem window_congr {B B' : Set ℝ} (he : B =ᵐ[volume] B') (p q r : ℝ≥0∞) (G : M → F) :
    windowNorm h B p G = windowNorm h B' p G ∧ windowMixed h B q r G = windowMixed h B' q r G := by
  constructor
  · rw [windowNorm,windowNorm,Measure.restrict_congr_set ((clock_quasi h).preimage_ae_eq he)]
  · rw [windowMixed,windowMixed,Atoms.FramedSlab.mixedOn,Atoms.FramedSlab.mixedOn,
      Measure.restrict_congr_set he]

/-- The norms are bounded by the norms over all times and vanish for a null set of times. -/
theorem window_bounds {B : Set ℝ} (hB : B ⊆ J.carrier) (p q r : ℝ≥0∞) (G : M → F) :
    windowNorm h B p G ≤ spaceNorm h p G ∧ windowMixed h B q r G ≤ mixedNorm h q r G ∧
      (volume B = 0 → windowNorm h B p G = 0 ∧ windowMixed h B q r G = 0) := by
  refine ⟨eLpNorm_mono_measure G Measure.restrict_le_self,
    eLpNorm_mono_measure _ (Measure.restrict_mono hB le_rfl),fun hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := window_congr h (ae_eq_empty.mpr hz) p q r G
  rw [h₁,h₂,windowNorm,windowMixed,Atoms.FramedSlab.mixedOn,preimage_empty,Measure.restrict_empty,
    Measure.restrict_empty,eLpNorm_measure_zero,eLpNorm_measure_zero]
  exact ⟨rfl,rfl⟩

/-- Lemma `st:fd152-1:time-restriction`. A set of times which is measurable for the completed
measure has a Borel version, and the norms over it do not depend on the version. -/
theorem time_restriction {T : Set ℝ} (hT : NullMeasurableSet T volume) (hs : T ⊆ J.carrier)
    (p q r : ℝ≥0∞) (G : M → F) :
    ∃ B ⊆ J.carrier, MeasurableSet B ∧ B =ᵐ[volume] T ∧
      (∀ B', B' =ᵐ[volume] T → windowNorm h B' p G = windowNorm h B p G ∧
        windowMixed h B' q r G = windowMixed h B q r G) ∧
      windowNorm h B p G ≤ spaceNorm h p G ∧ windowMixed h B q r G ≤ mixedNorm h q r G ∧
      (volume T = 0 → windowNorm h B p G = 0 ∧ windowMixed h B q r G = 0) := by
  obtain ⟨B,hB,hm,he⟩ := hT.exists_measurable_subset_ae_eq
  obtain ⟨h₁,h₂,h₃⟩ := window_bounds h (hB.trans hs) p q r G
  exact ⟨B,hB.trans hs,hm,he,fun B' hB' => window_congr h (hB'.trans he.symm) p q r G,h₁,h₂,
    fun hz => h₃ ((measure_congr he).trans hz)⟩

end Time
end Curvature.Strichartz
