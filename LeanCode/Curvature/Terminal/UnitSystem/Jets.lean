import Curvature.Terminal.Conversion
import Curvature.Terminal.UnitSystem.Interior

/-!
# The curvature on the scale of the first-order array

Step 3 of `st:terminal-all:elliptic-step`. Each multi-index has an
ordered word. The conversion replaces a word of derivatives of the
curvature by the intrinsic length of the ambient jet and by products of
degree `j+2` with two factors. The Euclidean volume is at most four times
the metric volume. This gives `Z(t) ≤ C (H_m + η R^{2m-1})` with a constant
depending on `m` only.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Harmonic.ExteriorChart.Orders (Terms Valid cost cost_nonneg)
open Calculus.ProductDerivative (Index Field Word Data ordered)
open DivCurl (TimeOrientation MaximalVacuum)
open Interpolation (constant constant_ge)
open RicciCoordinates (part)
open Weighted (StringIndex vol degree unweightedNorm jetCount)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

/-- An ordered word for a multi-index. -/
theorem index_word (α : Weighted.Index) : ∃ W : Word, W.length = degree α ∧
    W.map RicciCoordinates.axis = Sobolev.coordinateDirections α := by
  have he : ((List.finRange 3).flatMap fun i => List.replicate (α i) i).map
      (RicciCoordinates.axis (d := 3)) = Sobolev.coordinateDirections α := by
    rw [List.map_flatMap,Sobolev.coordinateDirections]
    refine congrArg (List.flatMap · _) (funext fun i => ?_)
    rw [List.map_replicate]
    rfl
  refine ⟨_,?_,he⟩
  rw [← coordinate_length α,← he,List.length_map]

section Words

variable {ρ : ℝ} {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f (Weighted.ball ρ))
include hf

/-- The weak derivative of a smooth function along a word. -/
theorem derivative_ordered (α : Weighted.Index) : ∃ W : Word, W.length = degree α ∧
    Weighted.derivative (Weighted.ball ρ) α f =ᵐ[vol (Weighted.ball ρ)] ordered W f := by
  obtain ⟨W,hW,he⟩ := index_word α
  refine ⟨W,hW,?_⟩
  have hc : ContDiffOn ℝ (degree α : ℕ) f (Weighted.ball ρ) :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have hw := (Sobolev.classical_weak (U := Weighted.ball ρ) hc α le_rfl).1
  rw [ordered,he]
  exact Weighted.derivative_unique hw

theorem ordered_norm (W : Word) : eLpNorm (ordered W f) 2 (vol (Weighted.ball ρ)) ≤
    unweightedNorm (Weighted.ball ρ) W.length f := by
  have hc : ContDiffOn ℝ (W.length : ℕ) f (Weighted.ball ρ) :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have h := (Weighted.value_le_unweightedNorm (Weighted.ball ρ) 0 _).trans
    (word_norm_le (s := 0) hc W.get (zero_add _).le)
  rw [zero_add] at h
  have he : Weighted.directions W.get = W.map RicciCoordinates.axis := by
    rw [Weighted.directions,List.ofFn_get]
    rfl
  rwa [he] at h

end Words

section Ambient

variable {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
    {χ : OpenPartialHomeomorph M X}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {m : ℕ} {η : ℝ}

/-- The Euclidean volume is at most four times the metric volume. -/
theorem ambient_flat (S : Setting h χ m η) (hη : η ≤ threshold) (a : ℕ) :
    eLpNorm (fun y => h.WLength a (χ.symm y)) 2 (vol (Weighted.ball 3)) ≤
      2 * ambientSize h χ a 3 := by
  have hb : (Weighted.ball 3 : Set X) = ball 0 3 := ball_eq 3
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.eLpNorm_two_sq,mul_pow,ambient_integral S.target S.chart,hb,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
  have hy' : y ∈ χ.target := S.target (ball_subset_closedBall hy)
  have hdet := (det_bounds (Harmonic.metricMatrix_two h.spatial S.chart |>.symm y hy')
    (metric_near S hη hy)).1
  have hd : 1/4 ≤ √(metric (g := g) (j := j) χ y).det :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1/4:ℝ)^2 ≤ 1/8).trans hdet)
  have h₁ : (1:ℝ≥0∞) ≤ 2 ^ 2 * ENNReal.ofReal √(metric (g := g) (j := j) χ y).det := by
    rw [show (2:ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _ = ‖h.WLength a (χ.symm y)‖ₑ ^ 2 * 1 := (mul_one _).symm
    _ ≤ ‖h.WLength a (χ.symm y)‖ₑ ^ 2 *
        (2 ^ 2 * ENNReal.ofReal √(metric (g := g) (j := j) χ y).det) := mul_le_mul_right h₁ _
    _ = _ := mul_left_comm _ _ _

end Ambient

/-- The curvature of order `m` on the ball of radius `t`. -/
theorem curvature_interior (m : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ m η → η ≤ threshold → η ≤ 1 → ∀ {t R : ℝ}, 1 ≤ t → t ≤ 3 → 1 ≤ R →
        Inputs m η R t (metric (g := g) (j := j) χ) (second h χ) →
          Zsize h χ m t ≤ C * (jetSize h χ m + ENNReal.ofReal (η * R ^ (2*m-1))) := by
  choose C L hC hL hb using conversion.{u₁,u₂,u₃,u₄}
  let D (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal (C q) * 2 +
    ENNReal.ofReal (C q) * ((L q).length * ENNReal.ofReal (constant m))
  have hD (q : ℕ) : D q ≠ ⊤ := by finiteness
  refine ⟨256 * (jetCount m * ∑ q ∈ Finset.range (m+1), D q),?_,?_⟩
  · refine ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (Weighted.jetCount_lt_top m).ne ?_)
    exact ENNReal.sum_ne_top.mpr fun q _ => hD q
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η S hη h₁ t R ht ht' hR hin
  let E := jetSize h χ m + ENNReal.ofReal (η * R ^ (2*m-1))
  have hdata := chart_data h χ S.chart
  have hball : (Weighted.ball t : Set X) ⊆ ball 0 3 := (ball_eq t).le.trans (ball_subset_ball ht')
  have hsub : (Weighted.ball t : Set X) ⊆ χ.target :=
    hball.trans (ball_subset_closedBall.trans S.target)
  have hs (l : RIndex) : ContDiffOn ℝ ∞ (fun x => curvature h χ x l) (Weighted.ball t) :=
    (curvature_smooth h χ S.chart l).mono hsub
  have hm {f : X → ℝ} (hf : ContinuousOn f χ.target) :
      AEStronglyMeasurable f (vol (Weighted.ball t)) :=
    (hf.mono hsub).aestronglyMeasurable (Weighted.ball t).isOpen.measurableSet
  have hword (l : RIndex) (W : Word) (hW : W.length ≤ m) :
      eLpNorm (ordered W fun x => curvature h χ x l) 2 (vol (Weighted.ball t)) ≤
        D W.length * E := by
    have hp : ∀ x ∈ ball (0:X) 3, ‖ordered W (fun x => curvature h χ x l) x‖ ≤
        C W.length * h.WLength W.length (χ.symm x) +
          C W.length * cost (L W.length) (metric (g := g) (j := j) χ) (second h χ) x := by
      intro x hx
      refine le_trans ?_ (hb W.length S hW hη x hx)
      rw [derivativeLength,magnitude,Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      refine Eq.trans_le ?_ (Finset.single_le_sum
        (f := fun i : RIndex × StringIndex W.length =>
          word (curvature h χ) W.length x i.1 i.2 ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (l,W.get)))
      change _ = Sobolev.directional (Weighted.directions W.get) _ x ^ 2
      rw [Weighted.directions,List.ofFn_get]
      rfl
    have hW₁ : ContinuousOn (fun x => C W.length * h.WLength W.length (χ.symm x)) χ.target :=
      ((h.continuous_WLength _).comp_continuousOn χ.continuousOn_symm).const_mul _
    have hW₂ := (cost_continuous hdata (L W.length)).const_mul (C W.length)
    have hmono : eLpNorm (ordered W fun x => curvature h χ x l) 2 (vol (Weighted.ball t)) ≤
        eLpNorm (fun x => C W.length * h.WLength W.length (χ.symm x) +
          C W.length * cost (L W.length) (metric (g := g) (j := j) χ) (second h χ) x) 2
            (vol (Weighted.ball t)) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [ae_restrict_mem (Weighted.ball t).isOpen.measurableSet] with x hx
      exact (hp x (hball hx)).trans (le_abs_self _)
    refine hmono.trans ((eLpNorm_add_le (hm hW₁) (hm hW₂) (by norm_num)).trans ?_)
    have e₁ := (eLpNorm_mono_measure (p := 2) (fun y => h.WLength W.length (χ.symm y))
      (Measure.restrict_mono_set volume (hball.trans (ball_eq 3).ge))).trans
        (ambient_flat S hη W.length)
    have e₂ := cost_bound hin hdata (((ball_eq t).ge).trans hsub) S.positive.le h₁ hR ht hW
      (hL W.length)
    have e₃ : ambientSize h χ W.length 3 ≤ E :=
      (Finset.single_le_sum (f := fun a => ambientSize h χ a 3) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hW))).trans (self_le_add_right _ _)
    have e₄ : ENNReal.ofReal (constant m * (η * R ^ (2*m-1))) ≤
        ENNReal.ofReal (constant m) * E := by
      rw [ENNReal.ofReal_mul (zero_le_one.trans (constant_ge m))]
      exact mul_le_mul_right (self_le_add_left _ _) _
    have f₁ := (scale_length (μ := vol (Weighted.ball t)) (hC W.length).le).trans
      (mul_le_mul_right (e₁.trans (mul_le_mul_right e₃ 2)) (ENNReal.ofReal (C W.length)))
    have f₂ := (scale_length (μ := vol (Weighted.ball t)) (hC W.length).le).trans
      (mul_le_mul_right (e₂.trans (mul_le_mul_right e₄ _)) (ENNReal.ofReal (C W.length)))
    refine (add_le_add f₁ f₂).trans_eq ?_
    simp only [D]
    ring
  have hfield (l : RIndex) : unweightedNorm (Weighted.ball t) m (fun x => curvature h χ x l) ≤
      jetCount m * ((∑ q ∈ Finset.range (m+1), D q) * E) := by
    refine Weighted.unweightedNorm_le_of_partials fun α => ?_
    obtain ⟨W,hW,he⟩ := derivative_ordered (hs l) α.val
    have hα : W.length ≤ m := hW.trans_le (Weighted.mem_indices.mp α.property)
    rw [eLpNorm_congr_ae he]
    refine (hword l W hα).trans (mul_le_mul_left ?_ _)
    exact Finset.single_le_sum (f := D) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hα))
  change (∑ l, unweightedNorm (Weighted.ball t) m fun x => curvature h χ x l) ≤
    256 * (jetCount m * ∑ q ∈ Finset.range (m+1), D q) * E
  refine (Finset.sum_le_sum fun l _ => hfield l).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  push_cast
  ring

end Curvature.Terminal.UnitSystem
