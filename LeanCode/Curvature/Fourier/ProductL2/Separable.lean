import Curvature.Fourier.Background.Approximation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Separable slice spaces and measurable approximation

Part 1, `st:fourier:product-L2`. Scalar L² separability gives a
measure-dense family by restricting to the subspace of indicators.
This needs no countable-generation hypothesis on the σ-algebra.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology symmDiff

noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E]

theorem measure_separable (ν : Measure Y) [SeparableSpace (Lp ℝ 2 ν)] :
    MeasureTheory.IsSeparable ν := by
  let D := {s : Set Y // MeasurableSet s ∧ ν s ≠ ∞}
  let ind (s : D) : Lp ℝ 2 ν := indicatorConstLp 2 s.property.1 s.property.2 1
  letI : Nonempty D := ⟨⟨∅,MeasurableSet.empty,by simp⟩⟩
  letI : Nonempty (range ind) := Set.range_nonempty ind |>.to_subtype
  obtain ⟨u,hu⟩ := exists_dense_seq (range ind)
  choose s hs using fun n => (u n).property
  refine ⟨range (fun n => (s n).val),countable_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (s n).property.1
  intro t ht hv ε hε
  let a : D := ⟨t,ht,hv⟩
  obtain ⟨n,hn⟩ := hu.exists_dist_lt (⟨ind a,a,rfl⟩ : range ind) (Real.sqrt_pos.mpr hε)
  change dist (ind a) (u n).val < _ at hn
  rw [← hs n] at hn
  dsimp only [ind] at hn
  rw [dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at hn
  refine ⟨(s n).val, mem_range_self n, (ENNReal.lt_ofReal_iff_toReal_lt ?_).mpr
    (lt_of_not_ge fun h => hn.not_ge (Real.sqrt_le_sqrt h))⟩
  have hh := (s n).property.2
  finiteness

theorem separable (ν : Measure Y) [SeparableSpace (Lp ℝ 2 ν)]
    (E : Type*) [NormedAddCommGroup E] [SeparableSpace E] : SeparableSpace (Lp E 2 ν) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI := measure_separable ν
  infer_instance

variable {H : Type*} [NormedAddCommGroup H] [SeparableSpace H]

/-- At each precision, use the first point of the dense sequence in the ball.
The same choice serves for slice measurability and joint representatives. -/
theorem approximate (F : X → H) (h : ∀ b, Measurable fun x => dist (F x) b) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      (∀ n x, dist (F x) (denseSeq H (k n x)) < (1/2:ℝ)^n) ∧
      ∀ x, Tendsto (fun n => denseSeq H (k n x)) atTop (𝓝 (F x)) := by
  classical
  have ha (n : ℕ) (x : X) : ∃ j, dist (F x) (denseSeq H j) < (1/2:ℝ)^n :=
    (denseRange_denseSeq H).exists_dist_lt (F x) (by positivity)
  let k := fun n x => Nat.find (ha n x)
  have he (n x) : dist (F x) (denseSeq H (k n x)) < (1/2:ℝ)^n := Nat.find_spec (ha n x)
  refine ⟨k, fun n => measurable_find (ha n)
    (fun j => measurableSet_lt (h _) measurable_const), he, fun x => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (he n x).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem stronglyMeasurable_of_dist (F : X → H)
    (h : ∀ b, Measurable fun x => dist (F x) b) : StronglyMeasurable F := by
  borelize H
  obtain ⟨k,hk,_,ht⟩ := approximate F h
  have hd : Measurable (denseSeq H) := measurable_of_countable _
  exact stronglyMeasurable_of_tendsto atTop (fun n => (hd.comp (hk n)).stronglyMeasurable)
    (tendsto_pi_nhds.mpr ht)

end Curvature.Fourier.ProductL2
