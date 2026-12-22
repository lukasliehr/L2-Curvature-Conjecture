import Curvature.Initial.GlobalGram.Finite
import Curvature.Initial.GlobalGram.Convergence
import Curvature.Sobolev.Operators

/-!
# Extension and the infinite Gram estimates

For `st:scalar-assembly:global-Gram-thm`, uniqueness requires
only agreement on the bounded-frequency subspace. The Gram
inequality is closed under limits. Every finite tail uses the
exact complementary indicator, and the sum of long pairings
is an absolutely convergent sum indexed by ordered pairs.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open FIO (Scalar)
open Bounds (D)

abbrev Operator := Scalar →L[ℂ] Scalar

def term (J : ℕ) (U : Operator) (f : Scalar) (p : LongPairs J) :=
  ‖⟪U (piece f p.val.2).val,U (piece f p.val.1).val⟫_ℂ‖

structure Estimates (J : ℕ) (z ρ R : ℝ) (U : Operator) : Prop where
  gram : ∀ f, |‖U f‖^2 - z * ‖f‖^2| ≤ coarse J ρ R * ‖f‖^2
  improved : 1 ≤ J → ∀ f, |‖U f‖^2 - z * ‖f‖^2| ≤
    ((3 + 2 * √(6 * (J:ℝ) - 1)) * ρ + 24 * R * ((2:ℝ)^J)⁻¹) * ‖f‖^2
  series : ∀ f, HasSum (fun j => U (piece f j).val) (U f)
  tail_bound : ∀ f n, ∀ I : Finset ℕ, (∀ j ∈ I, n < j) →
    ‖∑ j ∈ I, U (piece f j).val‖^2 ≤ (z + coarse J ρ R) * ‖tail f n‖^2
  tail_improved : 1 ≤ J → ∀ f n, ∀ I : Finset ℕ, (∀ j ∈ I, n < j) →
    ‖∑ j ∈ I, U (piece f j).val‖^2 ≤
      (z + ((3 + 2 * √(6 * (J:ℝ) - 1)) * ρ + 24 * R * ((2:ℝ)^J)⁻¹)) * ‖tail f n‖^2
  summable : ∀ f, Summable (term J U f)
  absolute : ∀ f, ∑' p, term J U f p ≤ 12 * R * ((2:ℝ)^J)⁻¹ * ‖f‖^2

namespace Comparison
variable {T : Map} {J : ℕ} {z ρ R : ℝ} (H : Comparison T J z ρ R)
include H

theorem error_nonneg : 0 ≤ error J ρ R := by
  have := H.ρ_nonneg
  have := H.R_nonneg
  unfold error short
  positivity

theorem core_bound (f : D) : ‖T f‖ ≤ √(z + error J ρ R) * ‖f‖ := by
  have hp := add_nonneg H.z_nonneg H.error_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp,add_mul]
  change ‖T f‖^2 ≤ z * ‖f.val‖^2 + error J ρ R * ‖f.val‖^2
  linarith [(abs_le.mp (H.core f)).2]

variable {U : Operator} (ha : ∀ f : D, U f.val = T f)
include ha

theorem limit (f : Scalar) : |‖U f‖^2 - z * ‖f‖^2| ≤ error J ρ R * ‖f‖^2 := by
  have ht := part_limit f
  have hs := ht.norm.pow 2
  have hu := (U.continuous.continuousAt.tendsto.comp ht).norm.pow 2
  refine le_of_tendsto_of_tendsto (hu.sub (tendsto_const_nhds.mul hs)).abs
    (tendsto_const_nhds.mul hs) (.of_forall fun I => ?_)
  dsimp only [Function.comp_apply]
  rw [ha]
  exact H.core _

theorem gram (f : Scalar) : |‖U f‖^2 - z * ‖f‖^2| ≤ coarse J ρ R * ‖f‖^2 :=
  (H.limit ha f).trans (mul_le_mul_of_nonneg_right (error_le J R H.ρ_nonneg) (sq_nonneg _))

theorem tail_sharp (f : Scalar) (n : ℕ) (I : Finset ℕ) (hI : ∀ j ∈ I, n < j) :
    ‖∑ j ∈ I, U (piece f j).val‖^2 ≤ (z + error J ρ R) * ‖tail f n‖^2 := by
  have hp := add_nonneg H.z_nonneg H.error_nonneg
  have he : ∑ j ∈ I, U (piece f j).val = U (part f I).val := by
    rw [part,Submodule.coe_sum,map_sum]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (part_tail_le f hI) 2) hp)
  rw [add_mul]
  linarith [(abs_le.mp (H.limit ha (part f I).val)).2]

theorem tail_bound (f : Scalar) (n : ℕ) (I : Finset ℕ) (hI : ∀ j ∈ I, n < j) :
    ‖∑ j ∈ I, U (piece f j).val‖^2 ≤ (z + coarse J ρ R) * ‖tail f n‖^2 :=
  (H.tail_sharp ha f n I hI).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (error_le J R H.ρ_nonneg)) (sq_nonneg _))

theorem series_bound (f : Scalar) :
    Summable (term J U f) ∧ ∑' p, term J U f p ≤ 12 * R * ((2:ℝ)^J)⁻¹ * ‖f‖^2 := by
  have hs := long_series J (F := fun j k => ‖entry T f j k‖) (fun _ _ => norm_nonneg _)
    (C := 12 * R * ((2:ℝ)^J)⁻¹ * ‖f‖^2) (fun I =>
      (H.long_abs f I).trans (mul_le_mul_of_nonneg_left (sum_sq_le f I)
        (by have := H.R_nonneg; positivity)))
  have he : term J U f = fun p : LongPairs J => ‖entry T f p.val.1 p.val.2‖ :=
    funext fun p => by rw [term,ha,ha]; rfl
  rw [he]
  exact hs

theorem estimates : Estimates J z ρ R U where
  gram := H.gram ha
  improved hJ f := by simpa only [error,short_positive hJ] using H.limit ha f
  series f := (decomposition f).map U U.continuous
  tail_bound := H.tail_bound ha
  tail_improved hJ f n I hI := by
    simpa only [error,short_positive hJ] using H.tail_sharp ha f n I hI
  summable f := (H.series_bound ha f).1
  absolute f := (H.series_bound ha f).2

omit ha in
theorem extension : ∃ U : Operator, (∀ f : D, U f.val = T f) ∧
    (∀ S : Operator, (∀ f : D, S f.val = T f) → S = U) ∧ Estimates J z ρ R U := by
  let L : D →L[ℂ] Scalar := T.mkContinuous (√(z + error J ρ R)) H.core_bound
  obtain ⟨U,hu,_,hU⟩ := Sobolev.extension_of_dense_submodule D dense L
  exact ⟨U,hu,hU,H.estimates hu⟩

end Comparison
end Curvature.Initial.GlobalGram
