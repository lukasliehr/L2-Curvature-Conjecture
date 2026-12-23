import Curvature.Optical.Lapse.Bounds.Hessian
import Curvature.Optical.Lapse.Bounds.Low
import Curvature.Optical.Lapse.Bounds.Norms

/-!
# Higher spatial lapse derivatives

Lemma `st:fd109-1:lapse-spatial`. The connection array and `a = ∇log n` have all norms between the
second and the sixth on a leaf. Products of these with the first derivatives of the arrays bound the
third norm of `∇²n` and the norm of `∇∇²n` with exponent 3/2.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (len len_continuous len_nonneg)
open Bel (ChartPoint)
open GlobalChart (sobolevFactor)
open Green.LogLapse (P dK)
open Harmonic (X volumeMeasure)
open ReferenceLapse (eLpNorm_sum_le eLpNorm_scale)

/-- A common constant for the arrays of a leaf. -/
def arrayFactor (Λ : ℝ) : ℝ := max 1 (sobolevFactor Λ) + lapseFactor Λ

theorem one_le_arrayFactor {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ arrayFactor Λ :=
  (le_max_left _ _).trans (le_add_of_nonneg_right (lapseFactor_pos hΛ).le)

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ}

/-- The arrays of a leaf with a common constant. -/
structure ArrayBounds (ht : t ∈ Icc 0 s) : Prop where
  spatial : ∀ p : ℝ≥0∞, 2 ≤ p → p ≤ 6 → eLpNorm (fun x => len B.spatial (t,x)) p
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  aa : ∀ p : ℝ≥0∞, 2 ≤ p → eLpNorm (fun x => len B.aa (t,x)) p
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  temporal : eLpNorm (fun x => len B.temporal (t,x)) 4
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  d_spatial : eLpNorm (fun x => len (B.d B.spatial) (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  d_temporal : eLpNorm (fun x => len (B.d B.temporal) (t,x)) 2
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  d_temporal_three : eLpNorm (fun x => len (B.d B.temporal) (t,x)) 3
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)
  dd_temporal : eLpNorm (fun x => len (B.d (B.d B.temporal)) (t,x)) (3/2)
    (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (arrayFactor Λ * η)

theorem array_bounds (hη : η ≤ provisionalThreshold Λ) (ht : t ∈ Icc 0 s) : B.ArrayBounds ht := by
  have h₀ := B.range.1
  have hL := lapseFactor_pos B.one
  have h₁ : η ≤ arrayFactor Λ * η := le_mul_of_one_le_left h₀ (one_le_arrayFactor B.one)
  have h₂ : max 1 (sobolevFactor Λ) * η ≤ arrayFactor Λ * η :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) h₀
  have h₃ : lapseFactor Λ * η ≤ arrayFactor Λ * η :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (zero_le_one.trans (le_max_left _ _))) h₀
  have le {a : ℝ} (ha : a ≤ arrayFactor Λ * η) {b : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal a) :
      b ≤ ENNReal.ofReal (arrayFactor Λ * η) := hb.trans (ENNReal.ofReal_le_ofReal ha)
  have L := B.leaf_inputs ht
  have hl : (fun x : X => len B.aa (t,x)) =
      (B.leaf_riemannian ht).differentialNorm fun x => Real.log (B.n (t,x)) :=
    funext fun x => (B.log_len ht x).symm
  refine ⟨fun p hp hp' => le h₂ ((B.leafNorm_eq ht _).symm.trans_le (B.connection_bound ht hp hp')),
    fun p hp => le h₃ ?_,le h₁ ((B.leafNorm_eq ht _).symm.trans_le L.temporal),
    le h₁ ((B.leafNorm_eq ht _).symm.trans_le L.d_spatial),
    le h₁ ((B.leafNorm_eq ht _).symm.trans_le L.d_temporal),
    le h₁ ((B.leafNorm_eq ht _).symm.trans_le L.d_temporal_three),
    le h₁ ((B.leafNorm_eq ht _).symm.trans_le L.dd_temporal)⟩
  rw [hl]
  exact (B.low_bounds hη ht).log p hp

end Data

/-- The constant of the higher spatial derivatives. -/
def spatialFactor (Λ : ℝ) : ℝ := 2 * arrayFactor Λ + 9 * arrayFactor Λ ^ 2 + 8 * arrayFactor Λ ^ 3

theorem spatialFactor_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < spatialFactor Λ := by
  have h := zero_lt_one.trans_le (one_le_arrayFactor hΛ)
  unfold spatialFactor
  positivity

namespace Data

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {t : ℝ}

/-- The two norms on one leaf with the explicit constant. -/
theorem spatial_bounds (hη : η ≤ provisionalThreshold Λ) (ht : t ∈ Icc 0 s) :
    eLpNorm (P (B.leaf_riemannian ht) fun x => B.n (t,x)) 3
        (volumeMeasure (B.leaf_riemannian ht)) +
      eLpNorm (dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
        (B.leaf_riemannian ht).toSmoothMetric fun x => B.n (t,x))) (3/2)
          (volumeMeasure (B.leaf_riemannian ht)) ≤ ENNReal.ofReal (spatialFactor Λ * η) := by
  have h₀ := B.range.1
  have hK := one_le_arrayFactor B.one
  have H := B.array_bounds hη ht
  set ν := volumeMeasure (B.leaf_riemannian ht)
  set ε := arrayFactor Λ * η with hε
  have hε₀ : 0 ≤ ε := mul_nonneg (zero_le_one.trans hK) h₀
  let ρ (x : X) := len B.spatial (t,x)
  let α (x : X) := len B.aa (t,x)
  let δ (x : X) := len (B.d B.temporal) (t,x)
  let σ (x : X) := len (B.d B.spatial) (t,x)
  let τ (x : X) := len (B.d (B.d B.temporal)) (t,x)
  have hdT := B.d_smooth B.temporal_smooth
  have cρ : Continuous ρ := len_continuous B.spatial_smooth ht
  have cα : Continuous α := len_continuous B.aa_smooth ht
  have cδ : Continuous δ := len_continuous hdT ht
  have cσ : Continuous σ := len_continuous (B.d_smooth B.spatial_smooth) ht
  have cτ : Continuous τ := len_continuous (B.d_smooth hdT) ht
  have hρ (x : X) : 0 ≤ ρ x := len_nonneg _ _
  have hα (x : X) : 0 ≤ α x := len_nonneg _ _
  have hδ (x : X) : 0 ≤ δ x := len_nonneg _ _
  have hσ (x : X) : 0 ≤ σ x := len_nonneg _ _
  have hτ (x : X) : 0 ≤ τ x := len_nonneg _ _
  let β (x : X) := ρ x + α x
  have cβ : Continuous β := cρ.add cα
  have hβ (x : X) : 0 ≤ β x := add_nonneg (hρ x) (hα x)
  have bβ (p : ℝ≥0∞) (hp : 2 ≤ p) (hp' : p ≤ 6) : eLpNorm β p ν ≤ ENNReal.ofReal (2 * ε) := by
    rw [two_mul]
    exact eLpNorm_sum_le cρ.aestronglyMeasurable cα.aestronglyMeasurable (one_le_two.trans hp)
      (fun x => (abs_of_nonneg (hβ x)).le) (H.spatial p hp hp') (H.aa p hp) hε₀ hε₀
  have m₁ : eLpNorm (fun x => β x * α x) 3 ν ≤ ENNReal.ofReal (2 * ε * ε) :=
    eLpNorm_mul_le holder_six_six cβ.aestronglyMeasurable cα.aestronglyMeasurable (by positivity)
      (bβ 6 (by norm_num) le_rfl) (H.aa 6 (by norm_num))
  have m₂ : eLpNorm (fun x => σ x * α x) (3/2) ν ≤ ENNReal.ofReal (ε * ε) :=
    eLpNorm_mul_le holder_two_six cσ.aestronglyMeasurable cα.aestronglyMeasurable hε₀ H.d_spatial
      (H.aa 6 (by norm_num))
  have m₃ : eLpNorm (fun x => β x * δ x) (3/2) ν ≤ ENNReal.ofReal (2 * ε * ε) :=
    eLpNorm_mul_le ((add_comm _ _).trans holder_two_six) cβ.aestronglyMeasurable
      cδ.aestronglyMeasurable (by positivity) (bβ 6 (by norm_num) le_rfl) H.d_temporal
  have m₄ : eLpNorm (fun x => β x * (β x * α x)) (3/2) ν ≤
      ENNReal.ofReal (2 * ε * (2 * ε * ε)) :=
    eLpNorm_mul_le holder_three_three cβ.aestronglyMeasurable (cβ.mul cα).aestronglyMeasurable
      (by positivity) (bβ 3 (by norm_num) (by norm_num)) m₁
  have scale {c : ℝ} (hc : 0 ≤ c) {F : X → ℝ} {A : ℝ}
      (hF : eLpNorm F (3/2) ν ≤ ENNReal.ofReal A) :
      eLpNorm (fun x => c * F x) (3/2) ν ≤ ENNReal.ofReal (c * A) :=
    eLpNorm_scale hc (fun x => by rw [abs_mul,abs_of_nonneg hc]) hF
  have b₁ : eLpNorm (P (B.leaf_riemannian ht) fun x => B.n (t,x)) 3 ν ≤
      ENNReal.ofReal (ε + 2 * ε * ε) :=
    eLpNorm_sum_le cδ.aestronglyMeasurable (cβ.mul cα).aestronglyMeasurable (by norm_num)
      (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.hessian_le ht x))
        H.d_temporal_three m₁ hε₀ (by positivity)
  have b₂ : eLpNorm (dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric fun x => B.n (t,x))) (3/2) ν ≤
        ENNReal.ofReal (ε + ε * ε + 3 * (2 * ε * ε) + 2 * (2 * ε * (2 * ε * ε))) := by
    have p₁ : eLpNorm (fun x => τ x + σ x * α x) (3/2) ν ≤ ENNReal.ofReal (ε + ε * ε) :=
      eLpNorm_sum_le cτ.aestronglyMeasurable (cσ.mul cα).aestronglyMeasurable one_le_three_halves
        (fun x => (abs_of_nonneg (add_nonneg (hτ x) (mul_nonneg (hσ x) (hα x)))).le)
          H.dd_temporal m₂ hε₀ (by positivity)
    have p₂ : eLpNorm (fun x => τ x + σ x * α x + 3 * (β x * δ x)) (3/2) ν ≤
        ENNReal.ofReal (ε + ε * ε + 3 * (2 * ε * ε)) :=
      eLpNorm_sum_le (cτ.add (cσ.mul cα)).aestronglyMeasurable
        ((cβ.mul cδ).const_mul 3).aestronglyMeasurable one_le_three_halves
          (fun x => (abs_of_nonneg (add_nonneg (add_nonneg (hτ x) (mul_nonneg (hσ x) (hα x)))
            (mul_nonneg (by norm_num) (mul_nonneg (hβ x) (hδ x))))).le) p₁ (scale (by norm_num) m₃)
              (by positivity) (by positivity)
    exact eLpNorm_sum_le ((cτ.add (cσ.mul cα)).add ((cβ.mul cδ).const_mul 3)).aestronglyMeasurable
      ((cβ.mul (cβ.mul cα)).const_mul 2).aestronglyMeasurable one_le_three_halves
        (fun x => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (B.third_le ht x)) p₂
          (scale zero_le_two m₄) (by positivity) (by positivity)
  refine (add_le_add b₁ b₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : η ^ 2 ≤ η := pow_le_of_le_one h₀ B.range.2 two_ne_zero
  have h₂ : η ^ 3 ≤ η := pow_le_of_le_one h₀ B.range.2 three_ne_zero
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (arrayFactor Λ))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg (zero_le_one.trans hK) 3)
  rw [hε,spatialFactor]
  linarith only [h₃,h₄]

end Data

/-- **Lemma** `st:fd109-1:lapse-spatial`. The constant is chosen before the length of the slab, the
size and the data, and `η = 0` is allowed. -/
theorem lapse_spatial (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ (s η : ℝ) (B : Data s Λ η),
    η ≤ provisionalThreshold Λ → ∀ (t : ℝ) (ht : t ∈ Icc 0 s),
      let hg := B.leaf_riemannian ht
      let n : X → ℝ := fun x => B.n (t,x)
      eLpNorm (P hg n) 3 (volumeMeasure hg) +
        eLpNorm (dK hg (Tensor.hessian Initial.basis hg.toSmoothMetric n)) (3/2)
          (volumeMeasure hg) ≤ ENNReal.ofReal (C * η) :=
  ⟨spatialFactor Λ,spatialFactor_pos hΛ,fun _ _ B hη _ ht => B.spatial_bounds hη ht⟩

end Curvature.Optical.Lapse
