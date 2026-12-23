import Curvature.Optical.Lapse.Bounds.Mixed
import Curvature.Optical.Lapse.Bounds.Root
import Curvature.Optical.Lapse.Bounds.Sheet

/-!
# Lapse traces on a transported family of planes

Lemma `st:fd109-1:lapse-traces`. The trace lemma on every leaf bounds the sections of `∇n`, `∇²n`
and `Tn`. For the section of `∇Tn` both factors are at most a measurable function of time from the
mixed estimates, whose second norm in time is bounded. A singleton interval has zero bulk measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (len slice_smooth)
open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Green.LogLapse (P dK)
open Harmonic (X volumeMeasure)

/-- The exponent 14/5 is between 2 and 42/13. -/
theorem between_two_mixed :
    ENNReal.ofReal (1-3/4) / 2 + ENNReal.ofReal (3/4) / (42/13) = (14/5:ℝ≥0∞)⁻¹ := by
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [h₂,← ofReal_fraction 42 13,← ofReal_fraction 14 5,← ENNReal.ofReal_div_of_pos two_pos,
    ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The constant of the lapse traces. -/
def traceFactor (Λ K : ℝ) : ℝ :=
  12 * K ^ 3 * (lapseFactor Λ + spatialFactor Λ + mixedFactor Λ)

theorem traceFactor_pos {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) : 0 < traceFactor Λ K := by
  have h₁ := lapseFactor_pos hΛ
  have h₂ := spatialFactor_pos hΛ
  have h₃ := mixedFactor_pos hΛ
  unfold traceFactor
  positivity

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η K s₀ s₁ : ℝ} (B : Data s Λ η) {t : ℝ} {f : ChartPoint → ℝ}

section Lengths

open scoped Classical in
/-- The length of the leaf differential of a slab function at a point, zero off the slab. -/
def gradientLength (f : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  if h : z.1 ∈ Icc 0 s then (B.leaf_riemannian h).differentialNorm (fun x => f (z.1,x)) z.2 else 0

open scoped Classical in
/-- The length of the leaf Hessian of a slab function at a point, zero off the slab. -/
def hessianLength (f : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  if h : z.1 ∈ Icc 0 s then P (B.leaf_riemannian h) (fun x => f (z.1,x)) z.2 else 0

theorem gradientLength_eq (ht : t ∈ Icc 0 s) : (fun x => B.gradientLength f (t,x)) =
    (B.leaf_riemannian ht).differentialNorm fun x => f (t,x) := funext fun _ => dif_pos ht

theorem hessianLength_eq (ht : t ∈ Icc 0 s) : (fun x => B.hessianLength f (t,x)) =
    P (B.leaf_riemannian ht) fun x => f (t,x) := funext fun _ => dif_pos ht

theorem gradientLength_continuous (hf : ContDiffOn ℝ ∞ f (slab s)) :
    ContinuousOn (B.gradientLength f) (slab s) := by
  have h : ContinuousOn (fun z => len (B.ds f) z) (slab s) :=
    (continuousOn_finsetSum _ fun i _ => (B.ds_smooth hf i).continuousOn.pow 2).sqrt
  exact h.congr fun z hz => (congrFun (B.gradientLength_eq hz.1) z.2).trans
    (B.differential_len hf hz.1 z.2)

theorem hessianLength_continuous (hf : ContDiffOn ℝ ∞ f (slab s)) :
    ContinuousOn (B.hessianLength f) (slab s) := by
  have h : ContinuousOn (fun z => arrayNorm fun p : Fin 3 × Fin 3 =>
      B.entry (B.hess f) p.1 p.2 z) (slab s) :=
    (continuousOn_finsetSum _ fun p _ =>
      (B.entry_smooth (B.hess_smooth hf) p.1 p.2).continuousOn.pow 2).sqrt
  exact h.congr fun z hz => (congrFun (B.hessianLength_eq hz.1) z.2).trans
    (B.hessian_len hf hz.1 z.2)

end Lengths

variable {B} (hη : η ≤ provisionalThreshold Λ) (hK : 1 ≤ K) (Φ : B.ChartFamily K s₀ s₁) (v : ℝ)
include hη hK

/-- The sections of `∇n`, `∇²n` and `Tn` at one time. -/
theorem section_bounds {A : ℝ≥0∞} (hA : ENNReal.ofReal (lapseFactor Λ * η) ≤ A)
    (hA' : ENNReal.ofReal (spatialFactor Λ * η) ≤ A) (ht : t ∈ Icc s₀ s₁) :
    eLpNorm (fun x => B.gradientLength B.n (t,x)) 2 (Φ.area v t) ≤
        ENNReal.ofReal (2 * K ^ 3) * A ∧
      eLpNorm (fun x => B.hessianLength B.n (t,x)) 2 (Φ.area v t) ≤
        ENNReal.ofReal (2 * K ^ 3) * A ∧
      eLpNorm (fun x => B.dT B.n (t,x)) 4 (Φ.area v t) ≤ ENNReal.ofReal (4 * K ^ 3) * A := by
  have ht' := Φ.mem ht
  have L := B.low_bounds hη ht'
  have Q := B.spatial_bounds hη ht'
  have hn : ContMDiff S 𝓘(ℝ,ℝ) ∞ fun x : X => B.n (t,x) :=
    contMDiff_iff_contDiff.mpr (slice_smooth B.lapse_smooth ht')
  have hT : ContMDiff S 𝓘(ℝ,ℝ) ∞ fun x : X => B.dT B.n (t,x) :=
    contMDiff_iff_contDiff.mpr (slice_smooth (B.dT_smooth B.lapse_smooth) ht')
  have o₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have o₃ : ENNReal.ofReal 3 = 3 := ENNReal.ofReal_ofNat 3
  rw [B.gradientLength_eq ht',B.hessianLength_eq ht',Φ.area_eq v ht]
  refine ⟨differential_root _ (Φ.map t) hK (Φ.comparable t ht) v hn (p := 2) (q := 2) one_lt_two
      (by norm_num) ?_ ?_,
    hessian_root _ (Φ.map t) hK (Φ.comparable t ht) v hn (p := 3/2) (q := 3) (by norm_num)
      (by norm_num) ?_ ?_,
    function_root _ (Φ.map t) hK (Φ.comparable t ht) v hT (L.rate.trans hA) (L.mixed.trans hA)⟩
  · rw [o₂]
    exact L.gradient.trans hA
  · rw [o₂]
    exact L.hessian.trans hA
  · rw [o₃]
    exact (le_self_add.trans Q).trans hA'
  · rw [ofReal_fraction 3 2]
    exact (le_add_self.trans Q).trans hA'

/-- The section of `∇Tn` at one time, in terms of the majorants of the mixed estimates. -/
theorem section_mixed {M₁ M₂ : ℝ≥0∞} (ht : t ∈ Icc s₀ s₁)
    (h₁ : B.gradientNorm (B.dT B.n) (42/13) t ≤ M₁)
    (h₂ : B.hessianNorm (B.dT B.n) (14/9) t ≤ M₂) :
    eLpNorm (fun x => B.gradientLength (B.dT B.n) (t,x)) 2 (Φ.area v t) ≤
      ENNReal.ofReal (2 * K ^ 3) * (ENNReal.ofReal (lapseFactor Λ * η) + M₁ + M₂) := by
  have ht' := Φ.mem ht
  have hs := slice_smooth (B.dT_smooth B.lapse_smooth) ht'
  have hT : ContMDiff S 𝓘(ℝ,ℝ) ∞ fun x : X => B.dT B.n (t,x) := contMDiff_iff_contDiff.mpr hs
  rw [B.gradientNorm_eq ht'] at h₁
  rw [B.hessianNorm_eq ht'] at h₂
  rw [B.gradientLength_eq ht',Φ.area_eq v ht]
  refine differential_root _ (Φ.map t) hK (Φ.comparable t ht) v hT (p := 14/9) (q := 14/5)
    (by norm_num) (by norm_num) ?_ ?_
  · rw [ofReal_fraction 14 5]
    exact eLpNorm_interpolate ((B.leaf_riemannian ht').continuous_differentialNorm
      (hT.of_le (by simp))).measurable ⟨by norm_num,by norm_num⟩ between_two_mixed
        (((B.low_bounds hη ht').mixed.trans le_self_add).trans le_self_add)
          ((h₁.trans le_add_self).trans le_self_add)
  · rw [ofReal_fraction 14 9]
    exact h₂.trans le_add_self

/-- The lapse traces with the explicit constant. -/
theorem trace_bounds : (⨆ t ∈ Icc s₀ s₁,
      (eLpNorm (fun x => B.gradientLength B.n (t,x)) 2 (Φ.area v t) +
        eLpNorm (fun x => B.hessianLength B.n (t,x)) 2 (Φ.area v t) +
          eLpNorm (fun x => B.dT B.n (t,x)) 4 (Φ.area v t))) +
    eLpNorm (B.hessianLength B.n) 2 (Φ.sheet v) +
      eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.sheet v) ≤
        ENNReal.ofReal (traceFactor Λ K * η) := by
  have h₀ := B.range.1
  have hL := lapseFactor_pos B.one
  have hS := spatialFactor_pos B.one
  have hM := mixedFactor_pos B.one
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hT := B.dT_smooth B.lapse_smooth
  set c := lapseFactor Λ + spatialFactor Λ + mixedFactor Λ with hc
  have hc₀ : 0 ≤ c * η := by positivity
  have hA : ENNReal.ofReal (lapseFactor Λ * η) ≤ ENNReal.ofReal (c * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hc,hS,hM]) h₀)
  have hA' : ENNReal.ofReal (spatialFactor Λ * η) ≤ ENNReal.ofReal (c * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hc,hL,hM]) h₀)
  have hsub : Icc s₀ s₁ ⊆ Icc 0 s := Icc_subset_Icc Φ.lower Φ.upper
  have hJ : volume.restrict (Icc s₀ s₁) ≤ volume.restrict (Icc 0 s) :=
    Measure.restrict_mono hsub le_rfl
  have hQ : Icc s₀ s₁ ×ˢ (univ : Set X) ⊆ slab s := prod_mono hsub Subset.rfl
  have b₁ : (⨆ t ∈ Icc s₀ s₁, (eLpNorm (fun x => B.gradientLength B.n (t,x)) 2 (Φ.area v t) +
      eLpNorm (fun x => B.hessianLength B.n (t,x)) 2 (Φ.area v t) +
        eLpNorm (fun x => B.dT B.n (t,x)) 4 (Φ.area v t))) ≤
      ENNReal.ofReal (2 * K ^ 3) * ENNReal.ofReal (c * η) +
        ENNReal.ofReal (2 * K ^ 3) * ENNReal.ofReal (c * η) +
          ENNReal.ofReal (4 * K ^ 3) * ENNReal.ofReal (c * η) := iSup₂_le fun t ht => by
    obtain ⟨h₁,h₂,h₃⟩ := section_bounds hη hK Φ v hA hA' ht
    exact add_le_add (add_le_add h₁ h₂) h₃
  have b₂ : eLpNorm (B.hessianLength B.n) 2 (Φ.sheet v) ≤
      ENNReal.ofReal (2 * K ^ 3) * ENNReal.ofReal (c * η) := by
    rw [Φ.sheet_norm v ((B.hessianLength_continuous B.lapse_smooth).mono hQ) two_ne_zero
      ENNReal.ofNat_ne_top]
    exact ((time_mono ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      (section_bounds hη hK Φ v hA hA' ht).2.1)).trans (eLpNorm_mono_measure _ hJ)).trans
        (time_const B.time.2 _)
  have b₃ : eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.sheet v) ≤
      ENNReal.ofReal (2 * K ^ 3) * ENNReal.ofReal (c * η) := by
    obtain ⟨M₁,M₂,a₁,a₂,h₁,h₂,hm⟩ := B.mixed_majorants hη
    rw [Φ.sheet_norm v ((B.gradientLength_continuous hT).mono hQ) two_ne_zero
      ENNReal.ofNat_ne_top]
    refine (((time_mono ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      section_mixed hη hK Φ v ht (h₁ t (hsub ht)) (h₂ t (hsub ht)))).trans
        (eLpNorm_mono_measure _ hJ)).trans (time_mul _)).trans (mul_le_mul_right ?_ _)
    refine (time_add (aemeasurable_const.add a₁) a₂ one_le_two).trans
      ((add_le_add (time_add aemeasurable_const a₁ one_le_two) le_rfl).trans ?_)
    rw [add_assoc]
    refine (add_le_add (time_const B.time.2 _) hm).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hc,hS]) h₀)
  refine (add_le_add (add_le_add b₁ b₂) b₃).trans ?_
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K ^ 3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * K ^ 3)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),traceFactor]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end Data

/-- **Lemma** `st:fd109-1:lapse-traces`. The constant is chosen before the length of the slab, the
size, the data, the interval `[s₀,s₁]`, the family of charts and the level v. A singleton interval
and `η = 0` are allowed. `Data.ChartFamily.area_eq` identifies `Φ.area v t` with the induced area
of the plane, and `Data.ChartFamily.sheet_lintegral` is the formula `dt dA_t` for `Φ.sheet v`. -/
theorem lapse_traces (Λ K : ℝ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (s η : ℝ) (B : Data s Λ η), η ≤ provisionalThreshold Λ →
    ∀ (s₀ s₁ : ℝ) (Φ : B.ChartFamily K s₀ s₁) (v : ℝ),
      (⨆ t ∈ Icc s₀ s₁, (eLpNorm (fun x => B.gradientLength B.n (t,x)) 2 (Φ.area v t) +
        eLpNorm (fun x => B.hessianLength B.n (t,x)) 2 (Φ.area v t) +
          eLpNorm (fun x => B.dT B.n (t,x)) 4 (Φ.area v t))) +
      eLpNorm (B.hessianLength B.n) 2 (Φ.sheet v) +
        eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.sheet v) ≤ ENNReal.ofReal (C * η) :=
  ⟨traceFactor Λ K,traceFactor_pos hΛ hK,fun _ _ _ hη _ _ Φ v =>
    Data.trace_bounds hη hK Φ v⟩

end Curvature.Optical.Lapse
