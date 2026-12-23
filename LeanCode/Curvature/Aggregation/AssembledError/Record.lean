import Curvature.Aggregation.AssembledError.Cuts
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# The two weighted signed error estimates

Definition `st:zp-s147:errors`. On every birth cut `[s,S]`, `0 ≤ s ≤ S`, of a normal product with
two signed phases, an error record bounds the errors `R_σ f = □ S_σ f` by `K_R η ‖λf‖₂` in
`L²(dV)`, and the pair `(R_σ f,d R_σ f)` by `K_R η ‖λ²f‖₂`, on all annular data. The signed sums
cost `√2 K_R η` times the Euclidean norm of the two independent data. The bounds on the whole slab
for single data already imply the record. Projection to the spatial differential decreases the
norm, also for signed sums.
-/

open Filter Manifold MeasureTheory Module Set IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space Sphere)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.NormalData (Event Family Sign)
open Optical.PhaseSlab (slabVolume)
open Optical.Slab (coord side)
open Optical.SlabCalculus (Regular region)
open ProductSlab.Impulse (sum_sign)
open Sobolev (Domain)
open Strichartz (Annular radialPower spectralNorm)

/-- Twice the squares dominate the square of a signed sum. -/
theorem signed_square (a : Sign → ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) :
    ∑ σ, ENNReal.ofReal c * a σ ≤
      ENNReal.ofReal (√2 * c) * (∑ σ, a σ ^ 2) ^ (1/2 : ℝ) := by
  have h : ∑ σ, a σ ≤ ENNReal.ofReal √2 * (∑ σ, a σ ^ 2) ^ (1/2 : ℝ) := by
    have h₁ := ENNReal.rpow_add_le_mul_rpow_add_rpow (a ⟨1,Or.inr rfl⟩) (a ⟨-1,Or.inl rfl⟩)
      one_le_two
    rw [sum_sign,sum_sign]
    have h₂ := ENNReal.rpow_le_rpow h₁ (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [← ENNReal.rpow_mul,show (2:ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at h₂
    refine h₂.trans_eq (congrArg₂ (· * ·) ?_ ?_)
    · rw [show (2:ℝ) - 1 = 1 by norm_num,ENNReal.rpow_one,Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),ENNReal.ofReal_ofNat]
    · norm_num [ENNReal.rpow_two]
  rw [← Finset.mul_sum,mul_comm √2 c,ENNReal.ofReal_mul hc,mul_assoc]
  gcongr

namespace PhaseProduct

variable {S : ℝ} (P : PhaseProduct S) {σ : Sign} {f g : Domain 3 → ℂ} {s s' : ℝ}

/-- The volume `dV` on the birth cut `[s,S]`. -/
abbrev cut (s : ℝ) : Measure Event := cutVolume P.slab s S

/-- The norm at weight two, the sum of the `L²(dV)` norms of a scalar and a covector. -/
def pairNorm (s : ℝ) (Y : Event → ℂ) (Z : Event → Event →L[ℝ] ℂ) : ℝ≥0∞ :=
  eLpNorm Y 2 (P.cut s) + covectorNorm P.slab s S Z

/-- The outputs do not depend on the Borel representative of the class `f`. -/
theorem outputs_congr (h : f =ᵐ[volume] g) :
    P.error σ f = P.error σ g ∧ P.errorDiff σ f = P.errorDiff σ g := by
  have h₁ : P.error σ f = P.error σ g := congrArg (Optical.SlabCalculus.box P.slab)
    (halfWave_congr h)
  exact ⟨h₁,funext fun p => congrArg (fun F => diff P.times F p) h₁⟩

omit P in
theorem regular_space {J : Time.Domain} {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : Event → F} (hv : Regular Space J m v) :
    ContDiffOn ℝ m v (side J.carrier Space) :=
  (hv (chartAt Space (0:Space)) (chart_mem_maximalAtlas _)).mono
    fun _ hz => ⟨hz.1,mem_univ _⟩

section Smooth

variable (hf : Annular f) (hg : Annular g)
include hf

/-- The error is smooth through both caps. -/
theorem error_smooth : ContDiffOn ℝ ∞ (P.error σ f) (Icc 0 S ×ˢ univ) :=
  contDiffOn_infty.mpr fun m =>
    regular_space (waveError_regular (P.smooth σ) P.slab hf m)

theorem errorDiff_continuous : ContinuousOn (P.errorDiff σ f) (Icc 0 S ×ˢ univ) :=
  (P.error_smooth hf).continuousOn_fderivWithin (NormalSlab.side_unique P.times Space) (by simp)

include hg in
/-- Both outputs are complex linear on the annular data. -/
theorem outputs_combine (a b : ℂ) {p : Event} (hp : p.1 ∈ Icc 0 S) :
    P.error σ (fun ξ => a * f ξ + b * g ξ) p = a * P.error σ f p + b * P.error σ g p ∧
      P.errorDiff σ (fun ξ => a * f ξ + b * g ξ) p =
        a • P.errorDiff σ f p + b • P.errorDiff σ g p :=
  ⟨waveError_combine P.slab (P.smooth σ) hf hg a b hp,
    waveDiff_combine P.slab (P.smooth σ) hf hg a b hp⟩

theorem error_measurable (s : ℝ) : AEStronglyMeasurable (P.error σ f) (P.cut s) := by
  have h : AEStronglyMeasurable (P.error σ f)
      ((slabVolume P.slab).restrict (Icc 0 S ×ˢ univ)) :=
    (P.error_smooth hf).continuousOn.aestronglyMeasurable (cut_measurable 0 S)
  have h₀ : (slabVolume P.slab).restrict (Icc 0 S ×ˢ univ) = slabVolume P.slab :=
    cutVolume_full P.slab (J := P.times) subset_rfl
  rw [h₀] at h
  exact h.mono_measure Measure.restrict_le_self

theorem errorDiff_length_measurable (s : ℝ) :
    AEStronglyMeasurable (fun p => covLength P.slab p (P.errorDiff σ f p)) (P.cut s) := by
  have h : AEStronglyMeasurable (fun p => covLength P.slab p (P.errorDiff σ f p))
      ((slabVolume P.slab).restrict (Icc 0 S ×ˢ univ)) :=
    (covLength_continuous (D := P.slab) subset_rfl
      (P.errorDiff_continuous hf)).aestronglyMeasurable (cut_measurable 0 S)
  have h₀ : (slabVolume P.slab).restrict (Icc 0 S ×ˢ univ) = slabVolume P.slab :=
    cutVolume_full P.slab (J := P.times) subset_rfl
  rw [h₀] at h
  exact h.mono_measure Measure.restrict_le_self

end Smooth

/-- On the singleton cut both norms are zero. -/
theorem singleton_norms (Y : Event → ℂ) (Z : Event → Event →L[ℝ] ℂ) :
    eLpNorm Y 2 (P.cut S) = 0 ∧ P.pairNorm S Y Z = 0 := by
  have h : cutVolume P.slab S S = 0 := cutVolume_singleton P.slab S
  have h₁ : eLpNorm Y 2 (P.cut S) = 0 := by rw [cut,h,eLpNorm_measure_zero]
  have h₂ : covectorNorm P.slab S S Z = 0 := by rw [covectorNorm,h,eLpNorm_measure_zero]
  exact ⟨h₁,by rw [pairNorm,h₁,h₂,add_zero]⟩

/-- Restriction to a later cut decreases both norms. -/
theorem norms_mono (h : s ≤ s') (Y : Event → ℂ) (Z : Event → Event →L[ℝ] ℂ) :
    eLpNorm Y 2 (P.cut s') ≤ eLpNorm Y 2 (P.cut s) ∧ P.pairNorm s' Y Z ≤ P.pairNorm s Y Z := by
  have h₁ : eLpNorm Y 2 (P.cut s') ≤ eLpNorm Y 2 (P.cut s) :=
    eLpNorm_mono_measure _ (cutVolume_mono P.slab h)
  exact ⟨h₁,add_le_add h₁ (covectorNorm_mono P.slab h Z)⟩

/-- Projection of the second output to the spatial differential may only decrease its norm. This
applies to every scalar and covector field, in particular to signed sums. -/
theorem pairNorm_spatial (s : ℝ) (Y : Event → ℂ) (Z : Event → Event →L[ℝ] ℂ) :
    eLpNorm Y 2 (P.cut s) + spatialNorm P.slab s S (fun p => (Z p).comp (.inr ℝ ℝ Space)) ≤
      P.pairNorm s Y Z := add_le_add le_rfl (spatialNorm_le P.slab Z)

end PhaseProduct

/-- An error record of `st:zp-s147:errors` with constants `K_R` and `η`. The bounds hold on every
birth cut `[s,S]`, for each sign and for signed sums of independent annular data. -/
structure ErrorRecord {S : ℝ} (P : PhaseProduct S) (K η : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : 0 < η
  first : ∀ s ∈ Icc 0 S, ∀ σ f, Annular f → eLpNorm (P.error σ f) 2 (P.cut s) ≤
    ENNReal.ofReal (K * η) * spectralNorm (radialPower 1 f)
  second : ∀ s ∈ Icc 0 S, ∀ σ f, Annular f → P.pairNorm s (P.error σ f) (P.errorDiff σ f) ≤
    ENNReal.ofReal (K * η) * spectralNorm (radialPower 2 f)
  first_sum : ∀ s ∈ Icc 0 S, ∀ f : Sign → Domain 3 → ℂ, (∀ σ, Annular (f σ)) →
    eLpNorm (fun p => ∑ σ, P.error σ (f σ) p) 2 (P.cut s) ≤
      ENNReal.ofReal (√2 * (K * η)) *
        (∑ σ, spectralNorm (radialPower 1 (f σ)) ^ 2) ^ (1/2 : ℝ)
  second_sum : ∀ s ∈ Icc 0 S, ∀ f : Sign → Domain 3 → ℂ, (∀ σ, Annular (f σ)) →
    P.pairNorm s (fun p => ∑ σ, P.error σ (f σ) p) (fun p => ∑ σ, P.errorDiff σ (f σ) p) ≤
      ENNReal.ofReal (√2 * (K * η)) *
        (∑ σ, spectralNorm (radialPower 2 (f σ)) ^ 2) ^ (1/2 : ℝ)

namespace ErrorRecord

variable {S : ℝ} {P : PhaseProduct S} {K η : ℝ}

/-- The norm at weight one is subadditive on signed sums of classical outputs. -/
theorem firstNorm_sum (s : ℝ) {f : Sign → Domain 3 → ℂ} (hf : ∀ σ, Annular (f σ)) :
    eLpNorm (fun p => ∑ σ, P.error σ (f σ) p) 2 (P.cut s) ≤
      ∑ σ, eLpNorm (P.error σ (f σ)) 2 (P.cut s) := by
  have h : (fun p => ∑ σ, P.error σ (f σ) p) = ∑ σ, P.error σ (f σ) :=
    funext fun p => (Finset.sum_apply p _ _).symm
  rw [h]
  exact eLpNorm_sum_le (fun σ _ => P.error_measurable (hf σ) s) one_le_two

/-- The norm at weight two is subadditive on signed sums of classical outputs. -/
theorem pairNorm_sum (s : ℝ) {f : Sign → Domain 3 → ℂ} (hf : ∀ σ, Annular (f σ)) :
    P.pairNorm s (fun p => ∑ σ, P.error σ (f σ) p) (fun p => ∑ σ, P.errorDiff σ (f σ) p) ≤
      ∑ σ, P.pairNorm s (P.error σ (f σ)) (P.errorDiff σ (f σ)) := by
  have h₁ := firstNorm_sum (P := P) s hf
  have h₂ : covectorNorm P.slab s S (fun p => ∑ σ, P.errorDiff σ (f σ) p) ≤
      ∑ σ, covectorNorm P.slab s S (P.errorDiff σ (f σ)) := by
    have h : (fun p => ∑ σ, P.errorDiff σ (f σ) p) = fun p =>
        P.errorDiff ⟨1,Or.inr rfl⟩ (f _) p + P.errorDiff ⟨-1,Or.inl rfl⟩ (f _) p :=
      funext fun p => sum_sign _
    rw [h,sum_sign]
    exact covectorNorm_add P.slab (P.errorDiff_length_measurable (hf _) s)
      (P.errorDiff_length_measurable (hf _) s)
  exact (add_le_add h₁ h₂).trans_eq Finset.sum_add_distrib.symm

/-- The bounds for single data on the whole slab imply the record on all cuts. -/
theorem of_bounds (hK : 1 ≤ K) (hη : 0 < η)
    (h₁ : ∀ σ f, Annular f → eLpNorm (P.error σ f) 2 (slabVolume P.slab) ≤
      ENNReal.ofReal (K * η) * spectralNorm (radialPower 1 f))
    (h₂ : ∀ σ f, Annular f → eLpNorm (P.error σ f) 2 (slabVolume P.slab) +
      eLpNorm (fun p => covLength P.slab p (P.errorDiff σ f p)) 2 (slabVolume P.slab) ≤
        ENNReal.ofReal (K * η) * spectralNorm (radialPower 2 f)) : ErrorRecord P K η := by
  have hc : 0 ≤ K * η := mul_nonneg (zero_le_one.trans hK) hη.le
  have h₀ : cutVolume P.slab 0 S = slabVolume P.slab :=
    cutVolume_full P.slab (J := P.times) subset_rfl
  have hf : ∀ s ∈ Icc 0 S, ∀ σ f, Annular f → eLpNorm (P.error σ f) 2 (P.cut s) ≤
      ENNReal.ofReal (K * η) * spectralNorm (radialPower 1 f) := fun s hs σ f hf =>
    (P.norms_mono hs.1 _ 0).1.trans (by rw [PhaseProduct.cut,h₀]; exact h₁ σ f hf)
  have hs : ∀ s ∈ Icc 0 S, ∀ σ f, Annular f → P.pairNorm s (P.error σ f) (P.errorDiff σ f) ≤
      ENNReal.ofReal (K * η) * spectralNorm (radialPower 2 f) := fun s hs σ f hf => by
    refine (P.norms_mono hs.1 _ _).2.trans ?_
    rw [PhaseProduct.pairNorm,covectorNorm,PhaseProduct.cut,h₀]
    exact h₂ σ f hf
  refine ⟨hK,hη,hf,hs,fun s h f ha => ?_,fun s h f ha => ?_⟩
  · refine (firstNorm_sum s ha).trans ?_
    exact (Finset.sum_le_sum fun σ _ => hf s h σ _ (ha σ)).trans (signed_square _ hc)
  · refine (pairNorm_sum s ha).trans ?_
    exact (Finset.sum_le_sum fun σ _ => hs s h σ _ (ha σ)).trans (signed_square _ hc)

end ErrorRecord
end Curvature.Aggregation.AssembledError
