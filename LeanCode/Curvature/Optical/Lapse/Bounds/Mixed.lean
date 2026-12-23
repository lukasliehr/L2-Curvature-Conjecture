import Curvature.Optical.Lapse.Bounds.MixedEntries
import Curvature.Optical.Lapse.Bounds.Spatial

/-!
# Time-integrated mixed lapse estimates

Lemma `st:fd109-1:lapse-mixed`. On every leaf the norms of `∇Tn` and `∇²Tn` with the exponents 42/13
and 14/9 are at most the norms of `TA_0` and `d(TA_0)` plus products of the leaf inputs. The slice
norms of the arrays are measurable in time, and the second norm over `[0,s]` gives the lemma.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (len len_continuous len_nonneg)
open Bel (ChartPoint)
open Green.LogLapse (P)
open Harmonic (X volumeMeasure)
open ReferenceLapse (eLpNorm_sum_le)

/-- The constant of the mixed estimates. -/
def mixedFactor (Λ : ℝ) : ℝ :=
  2 + 2 * arrayFactor Λ + 6 * arrayFactor Λ ^ 2 + 4 * arrayFactor Λ ^ 3

theorem mixedFactor_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < mixedFactor Λ := by
  have h := zero_lt_one.trans_le (one_le_arrayFactor hΛ)
  unfold mixedFactor
  positivity

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ} {f : ChartPoint → ℝ} {p : ℝ≥0∞}

/-- The leaf norm of the differential of a slab function, zero off the slab. -/
def gradientNorm (f : ChartPoint → ℝ) (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ ht : t ∈ Icc 0 s, eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => f (t,x)) p
    (volumeMeasure (B.leaf_riemannian ht))

/-- The leaf norm of the Hessian of a slab function, zero off the slab. -/
def hessianNorm (f : ChartPoint → ℝ) (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ ht : t ∈ Icc 0 s, eLpNorm (P (B.leaf_riemannian ht) fun x => f (t,x)) p
    (volumeMeasure (B.leaf_riemannian ht))

theorem gradientNorm_eq (ht : t ∈ Icc 0 s) : B.gradientNorm f p t =
    eLpNorm ((B.leaf_riemannian ht).differentialNorm fun x => f (t,x)) p
      (volumeMeasure (B.leaf_riemannian ht)) := iSup_pos ht

theorem hessianNorm_eq (ht : t ∈ Icc 0 s) : B.hessianNorm f p t =
    eLpNorm (P (B.leaf_riemannian ht) fun x => f (t,x)) p
      (volumeMeasure (B.leaf_riemannian ht)) := iSup_pos ht

/-- The norm of the differential is the leaf norm of the array of frame derivatives. -/
theorem gradientNorm_array (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) :
    B.gradientNorm f p t = B.leafNorm t p (B.ds f) := by
  rw [B.gradientNorm_eq ht,B.leafNorm_eq ht]
  exact congrArg (eLpNorm · p _) (funext fun x => B.differential_len hf ht x)

/-- The mixed norm of the differential is the one of the provisional data. -/
theorem gradientNorm_mixed (hf : ContDiffOn ℝ ∞ f (slab s)) (q p : ℝ≥0∞) :
    eLpNorm (B.gradientNorm f p) q (volume.restrict (Icc 0 s)) = B.mixed q p (B.ds f) :=
  eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
    B.gradientNorm_array hf ht)

/-- The slice norms of a smooth array are measurable in time. -/
theorem leafNorm_measurable {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) {p : ℝ} (hp : 1 ≤ p) :
    AEMeasurable (fun t => B.leafNorm t (ENNReal.ofReal p) U) (volume.restrict (Icc 0 s)) := by
  have hf : ContinuousOn (fun z : ChartPoint => √(∑ i, U i z ^ 2)) (slab s) :=
    (continuousOn_finsetSum _ fun i _ => (hU i).continuousOn.pow 2).sqrt
  exact (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
    (SliceBounds.slice_bounds_on B.time.1 B.density_continuous hf hp).1.aemeasurable

theorem dt_smooth {ι : Type*} {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s))
    (i : ι) : ContDiffOn ℝ ∞ (B.dt U i) (slab s) := B.dT_smooth (hU i)

section Leaf
variable (hη : η ≤ provisionalThreshold Λ) (ht : t ∈ Icc 0 s)
include hη ht

/-- The norm of `∇Tn` on a leaf. -/
theorem gradient_mixed : B.gradientNorm (B.dT B.n) (42/13) t ≤
    B.leafNorm t (42/13) (B.dt B.temporal) +
      ENNReal.ofReal (2 * (arrayFactor Λ * η) * (arrayFactor Λ * η)) := by
  have H := B.array_bounds hη ht
  have hε₀ : 0 ≤ arrayFactor Λ * η :=
    mul_nonneg (zero_le_one.trans (one_le_arrayFactor B.one)) B.range.1
  have cα := len_continuous B.aa_smooth ht
  have cρ := len_continuous B.spatial_smooth ht
  have cθ := len_continuous B.temporal_smooth ht
  have cκ : Continuous fun x : X => len B.spatial (t,x) + len B.temporal (t,x) := cρ.add cθ
  have hκ : eLpNorm (fun x : X => len B.spatial (t,x) + len B.temporal (t,x)) 4
      (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (2 * (arrayFactor Λ * η)) := by
    rw [two_mul]
    exact eLpNorm_sum_le cρ.aestronglyMeasurable cθ.aestronglyMeasurable (by norm_num)
      (fun x => (abs_of_nonneg (add_nonneg (len_nonneg _ _) (len_nonneg _ _))).le)
        (H.spatial 4 (by norm_num) (by norm_num)) H.temporal hε₀ hε₀
  rw [B.gradientNorm_array (B.dT_smooth B.lapse_smooth) ht,B.leafNorm_eq ht,B.leafNorm_eq ht]
  refine (eLpNorm_le_add (len_continuous (B.dt_smooth B.temporal_smooth) ht).aestronglyMeasurable
    (cκ.mul cα).aestronglyMeasurable ?_ fun x => (abs_of_nonneg (len_nonneg _ _)).trans_le
      (B.mixed_len ⟨ht,mem_univ _⟩)).trans (add_le_add le_rfl ?_)
  · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  · refine eLpNorm_mul_le holder_four cκ.aestronglyMeasurable cα.aestronglyMeasurable
      (by positivity) hκ (H.aa _ ?_)
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num

/-- The norm of `∇²Tn` on a leaf. -/
theorem hessian_mixed : B.hessianNorm (B.dT B.n) (14/9) t ≤
    B.leafNorm t (14/9) (B.d (B.dt B.temporal)) +
      ENNReal.ofReal (2 * (arrayFactor Λ * η)) * B.gradientNorm (B.dT B.n) (42/13) t +
        ENNReal.ofReal (4 * ((arrayFactor Λ * η) * (arrayFactor Λ * η))) := by
  have H := B.array_bounds hη ht
  set ε := arrayFactor Λ * η with hε
  have hε₀ : 0 ≤ ε := mul_nonneg (zero_le_one.trans (one_le_arrayFactor B.one)) B.range.1
  have hdT := B.d_smooth B.temporal_smooth
  have hT := B.dT_smooth B.lapse_smooth
  let ρ (x : X) := len B.spatial (t,x)
  let α (x : X) := len B.aa (t,x)
  let θ (x : X) := len B.temporal (t,x)
  let δ (x : X) := len (B.d B.temporal) (t,x)
  let σ (x : X) := len (B.d B.spatial) (t,x)
  let G (x : X) := len (B.ds (B.dT B.n)) (t,x)
  let τ (x : X) := len (B.d (B.dt B.temporal)) (t,x)
  have cρ : Continuous ρ := len_continuous B.spatial_smooth ht
  have cα : Continuous α := len_continuous B.aa_smooth ht
  have cθ : Continuous θ := len_continuous B.temporal_smooth ht
  have cδ : Continuous δ := len_continuous hdT ht
  have cσ : Continuous σ := len_continuous (B.d_smooth B.spatial_smooth) ht
  have cG : Continuous G := len_continuous (B.ds_smooth hT) ht
  have cτ : Continuous τ := len_continuous (B.d_smooth (B.dt_smooth B.temporal_smooth)) ht
  have h₁ : (1:ℝ≥0∞) ≤ 14/9 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have two (a b : X → ℝ) (ca : Continuous a) (cb : Continuous b) (ha : ∀ x, 0 ≤ a x)
      (hb : ∀ x, 0 ≤ b x) {q : ℝ≥0∞} (hq : 1 ≤ q)
      (hA : eLpNorm a q (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal ε)
      (hB : eLpNorm b q (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal ε) :
      eLpNorm (fun x => a x + b x) q (volumeMeasure (B.leaf_riemannian ht)) ≤
        ENNReal.ofReal (2 * ε) := by
    rw [two_mul]
    exact eLpNorm_sum_le ca.aestronglyMeasurable cb.aestronglyMeasurable hq
      (fun x => (abs_of_nonneg (add_nonneg (ha x) (hb x))).le) hA hB hε₀ hε₀
  have b₁ : eLpNorm (fun x => (ρ x + α x) * G x) (14/9) (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (2 * ε) * B.gradientNorm (B.dT B.n) (42/13) t := by
    rw [B.gradientNorm_array hT ht,B.leafNorm_eq ht]
    exact (eLpNorm_mul holder_three (cρ.add cα).aestronglyMeasurable
      cG.aestronglyMeasurable).trans (mul_le_mul' (two ρ α cρ cα (fun _ => len_nonneg _ _)
        (fun _ => len_nonneg _ _) (by norm_num) (H.spatial 3 (by norm_num) (by norm_num))
          (H.aa 3 (by norm_num))) le_rfl)
  have b₂ : eLpNorm (fun x => (σ x + δ x) * α x) (14/9) (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (2 * ε * ε) :=
    eLpNorm_mul_le holder_two (cσ.add cδ).aestronglyMeasurable cα.aestronglyMeasurable
      (by positivity) (two σ δ cσ cδ (fun _ => len_nonneg _ _) (fun _ => len_nonneg _ _)
        one_le_two H.d_spatial H.d_temporal) (H.aa 7 (by norm_num))
  have hδ : eLpNorm δ (28/11) (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal ε :=
    eLpNorm_interpolate cδ.measurable ⟨by norm_num,by norm_num⟩ between_two_three H.d_temporal
      H.d_temporal_three
  have b₃ : eLpNorm (fun x => (ρ x + θ x) * δ x) (14/9) (volumeMeasure (B.leaf_riemannian ht)) ≤
      ENNReal.ofReal (2 * ε * ε) :=
    eLpNorm_mul_le holder_four_two (cρ.add cθ).aestronglyMeasurable cδ.aestronglyMeasurable
      (by positivity) (two ρ θ cρ cθ (fun _ => len_nonneg _ _) (fun _ => len_nonneg _ _)
        (by norm_num) (H.spatial 4 (by norm_num) (by norm_num)) H.temporal) hδ
  have c₁ : Continuous fun x => (ρ x + α x) * G x := (cρ.add cα).mul cG
  have c₂ : Continuous fun x => (σ x + δ x) * α x := (cσ.add cδ).mul cα
  have c₃ : Continuous fun x => (ρ x + θ x) * δ x := (cρ.add cθ).mul cδ
  rw [B.hessianNorm_eq ht,B.leafNorm_eq ht]
  have p₁ := eLpNorm_le_add (c := fun x => τ x + (ρ x + α x) * G x) cτ.aestronglyMeasurable
    c₁.aestronglyMeasurable h₁ (μ := volumeMeasure (B.leaf_riemannian ht)) fun x =>
      (abs_of_nonneg (add_nonneg (len_nonneg _ _) (mul_nonneg (add_nonneg (len_nonneg _ _)
        (len_nonneg _ _)) (len_nonneg _ _)))).le
  have p₂ := eLpNorm_le_add (c := fun x => τ x + (ρ x + α x) * G x + (σ x + δ x) * α x)
    (cτ.add c₁).aestronglyMeasurable c₂.aestronglyMeasurable h₁
      (μ := volumeMeasure (B.leaf_riemannian ht)) fun x =>
        (abs_of_nonneg (add_nonneg (add_nonneg (len_nonneg _ _) (mul_nonneg (add_nonneg
          (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _))) (mul_nonneg (add_nonneg
            (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _)))).le
  have p₃ := eLpNorm_le_add (c := P (B.leaf_riemannian ht) fun x => B.dT B.n (t,x))
    ((cτ.add c₁).add c₂).aestronglyMeasurable c₃.aestronglyMeasurable h₁
      (μ := volumeMeasure (B.leaf_riemannian ht)) fun x =>
        (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.mixed_hessian_le ht x)
  refine p₃.trans ((add_le_add (p₂.trans (add_le_add (p₁.trans (add_le_add le_rfl b₁)) b₂))
    b₃).trans_eq ?_)
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end Leaf

/-- Measurable majorants in time of the two mixed norms, with the explicit constant. -/
theorem mixed_majorants (hη : η ≤ provisionalThreshold Λ) : ∃ M₁ M₂ : ℝ → ℝ≥0∞,
    AEMeasurable M₁ (volume.restrict (Icc 0 s)) ∧ AEMeasurable M₂ (volume.restrict (Icc 0 s)) ∧
    (∀ t ∈ Icc 0 s, B.gradientNorm (B.dT B.n) (42/13) t ≤ M₁ t) ∧
    (∀ t ∈ Icc 0 s, B.hessianNorm (B.dT B.n) (14/9) t ≤ M₂ t) ∧
    eLpNorm M₁ 2 (volume.restrict (Icc 0 s)) + eLpNorm M₂ 2 (volume.restrict (Icc 0 s)) ≤
      ENNReal.ofReal (mixedFactor Λ * η) := by
  have h₀ := B.range.1
  have hK := one_le_arrayFactor B.one
  set ε := arrayFactor Λ * η with hε
  have hε₀ : 0 ≤ ε := mul_nonneg (zero_le_one.trans hK) h₀
  let m₁ (t : ℝ) := B.leafNorm t (42/13) (B.dt B.temporal)
  let m₂ (t : ℝ) := B.leafNorm t (14/9) (B.d (B.dt B.temporal))
  have hT := B.dt_smooth B.temporal_smooth
  have am₁ : AEMeasurable m₁ (volume.restrict (Icc 0 s)) := by
    have h := B.leafNorm_measurable hT (p := 42/13) (by norm_num)
    rwa [ofReal_fraction 42 13] at h
  have am₂ : AEMeasurable m₂ (volume.restrict (Icc 0 s)) := by
    have h := B.leafNorm_measurable (B.d_smooth hT) (p := 14/9) (by norm_num)
    rwa [ofReal_fraction 14 9] at h
  have hb := B.bound
  rw [Fields.size] at hb
  have b₁ : eLpNorm m₁ 2 (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal η :=
    (le_add_self.trans le_self_add).trans hb
  have b₂ : eLpNorm m₂ 2 (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal η := le_add_self.trans hb
  let M₁ (t : ℝ) := m₁ t + ENNReal.ofReal (2 * ε * ε)
  let M₂ (t : ℝ) := m₂ t + ENNReal.ofReal (2 * ε) * M₁ t + ENNReal.ofReal (4 * (ε * ε))
  have aM₁ : AEMeasurable M₁ (volume.restrict (Icc 0 s)) := am₁.add_const _
  have aN : AEMeasurable (fun t => ENNReal.ofReal (2 * ε) * M₁ t) (volume.restrict (Icc 0 s)) :=
    aM₁.const_mul _
  have aM₂ : AEMeasurable M₂ (volume.restrict (Icc 0 s)) := (am₂.add aN).add_const _
  have n₁ : eLpNorm M₁ 2 (volume.restrict (Icc 0 s)) ≤ ENNReal.ofReal (η + 2 * ε * ε) := by
    rw [ENNReal.ofReal_add h₀ (by positivity)]
    exact (time_add am₁ aemeasurable_const one_le_two).trans
      (add_le_add b₁ (time_const B.time.2 _))
  have n₂ : eLpNorm M₂ 2 (volume.restrict (Icc 0 s)) ≤
      ENNReal.ofReal (η + 2 * ε * (η + 2 * ε * ε) + 4 * (ε * ε)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add h₀ (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε)]
    refine (time_add (am₂.add aN) aemeasurable_const one_le_two).trans
      (add_le_add ?_ (time_const B.time.2 _))
    exact (time_add am₂ aN one_le_two).trans (add_le_add b₂
      ((time_mul _).trans (mul_le_mul_right n₁ _)))
  refine ⟨M₁,M₂,aM₁,aM₂,fun t ht => B.gradient_mixed hη ht,fun t ht =>
    (B.hessian_mixed hη ht).trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_right (B.gradient_mixed hη ht) _)) le_rfl),(add_le_add n₁ n₂).trans ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : η ^ 2 ≤ η := pow_le_of_le_one h₀ B.range.2 two_ne_zero
  have h₂ : η ^ 3 ≤ η := pow_le_of_le_one h₀ B.range.2 three_ne_zero
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hK)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (arrayFactor Λ))
  have h₅ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg (zero_le_one.trans hK) 3)
  rw [hε,mixedFactor]
  linarith only [h₃,h₄,h₅]

end Data

/-- **Lemma** `st:fd109-1:lapse-mixed`. The constant is chosen before the length of the slab, the
size and the data, and `η = 0` is allowed. `Data.gradientNorm_mixed` identifies the first norm with
the mixed norm of the data for the array `e_i(Tn)`. -/
theorem lapse_mixed_norms (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s η : ℝ) (B : Data s Λ η), η ≤ provisionalThreshold Λ →
      eLpNorm (B.gradientNorm (B.dT B.n) (42/13)) 2 (volume.restrict (Icc 0 s)) +
        eLpNorm (B.hessianNorm (B.dT B.n) (14/9)) 2 (volume.restrict (Icc 0 s)) ≤
          ENNReal.ofReal (C * η) := by
  refine ⟨mixedFactor Λ,mixedFactor_pos hΛ,fun s η B hη => ?_⟩
  obtain ⟨M₁,M₂,-,-,h₁,h₂,h⟩ := B.mixed_majorants hη
  exact (add_le_add (time_mono ((ae_restrict_mem measurableSet_Icc).mono h₁))
    (time_mono ((ae_restrict_mem measurableSet_Icc).mono h₂))).trans h

end Curvature.Optical.Lapse
