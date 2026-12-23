import Curvature.Extension.Reference
import Curvature.Terminal.UnitSystem.Pair
import Curvature.Weighted.Conventions

/-!
# Weighted extension at order m+2

Corollary `st:terminal-all:extension`. The coordinate pair of a terminal
datum is admissible and its input norm is at most `η ≤ δ_*/2 < δ_*`.
The tame bound at order `m+2` and the interior estimate control the
selected extension in the weights `1+|x|` and `(1+|x|²)^{1/2}` with one
constant, chosen after the extension choices and the order. The bound
holds for every input that has the coordinate pair as its restriction to
the unit ball.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum)
open Extension.Classical (Choices Setup ReferenceData matrixField eSym multiNorm)
open Extension.Classical.Final (metricField)
open Weighted (weightedNorm unweightedNorm maxExponent)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

/-- The component sums on a ball depend on the values there. -/
theorem size_congr {U : Set X} {A A' K K' : X → Block} {r : ℝ} (hU : IsOpen U)
    (hr : closedBall (0:X) r ⊆ U) (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => difference A x i) U)
    (hK : ∀ i, ContDiffOn ℝ ∞ (fun x => matrix K x i) U) (ha : EqOn A' A (ball 0 r))
    (hk : EqOn K' K (ball 0 r)) (m : ℕ) : size A' K' r m = size A K r m := by
  have he {f f' : X → ℝ} {s : ℕ} (hf : ContDiffOn ℝ ∞ f U) (h : EqOn f' f (ball 0 r)) :
      unweightedNorm (Weighted.ball r) s f' = unweightedNorm (Weighted.ball r) s f := by
    refine ((mem_scalar hU hr hf s).1.unweighted_congr ?_).symm
    refine (ae_restrict_iff' (Weighted.ball r).isOpen.measurableSet).mpr (.of_forall fun x hx => ?_)
    exact (h ((ball_eq r).le hx)).symm
  unfold size
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => he (hA i) fun x hx => ?_)
    (Finset.sum_congr rfl fun i _ => he (hK i) fun x hx => ?_)
  · change A' x i.1 i.2 - _ = A x i.1 i.2 - _
    rw [ha hx]
  · change K' x i.1 i.2 = K x i.1 i.2
    rw [hk hx]

/-- The factor between the two weights at the orders of the corollary. -/
def weightFactor (m : ℕ) : ℝ :=
  max 1 (max (2 ^ (maxExponent (m+2) (-1/2) / 2)) (2 ^ (maxExponent (m+1) (-3/2) / 2)))

theorem weightFactor_one (m : ℕ) : 1 ≤ weightFactor m := le_max_left _ _

theorem weight_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (u v : X → E) :
    weightedNorm ⊤ (m+2) (-1/2) u + weightedNorm ⊤ (m+1) (-3/2) v ≤
      ENNReal.ofReal (weightFactor m) *
        (multiNorm ⊤ (m+2) (-1/2) u + multiNorm ⊤ (m+1) (-3/2) v) := by
  rw [mul_add]
  exact add_le_add
    ((Weighted.one_add_comparison ⊤ (m+2) (-1/2) u).2.1.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) _))
    ((Weighted.one_add_comparison ⊤ (m+1) (-3/2) v).2.1.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) _))

section Input

variable {c : Choices} (S : Setup c)
    {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
    {χ : OpenPartialHomeomorph M X} [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {m : ℕ} {η : ℝ}

theorem Setting.unit_ball (Z : Setting h χ m η) : closedBall (0:X) 1 ⊆ χ.target :=
  (closedBall_subset_closedBall (by norm_num)).trans Z.target

/-- The smallness on `B₃` gives an input norm at most `η`. -/
theorem input_small (Z : Setting h χ m η) :
    (pair h Z.chart (Setting.unit_ball Z)).δ ≤ ENNReal.ofReal η :=
  (input_size _ 0).trans ((add_le_add
    (H_mono (by norm_num) χ.open_target Z.target (metric_smooth h χ Z.chart) _)
    (H_mono (by norm_num) χ.open_target Z.target (second_smooth h χ Z.chart) _)).trans
      (le_self_add.trans Z.small))

/-- The coordinate pair with the strict threshold of the extension theorem. -/
def coordinateReference (Z : Setting h χ m η) (hη : η ≤ S.δ_star/2) : ReferenceData S where
  input := pair h Z.chart (Setting.unit_ball Z)
  strict := (input_small Z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff S.δ_star_range.1).mpr
    (hη.trans_lt (half_lt_self S.δ_star_range.1)))

end Input

/-- Corollary `st:terminal-all:extension`. The constant depends on the
extension choices and the order only. The first part says that the
coordinate pair is an admissible input below the threshold. The second
part concerns the joined fields of every input which is the coordinate
pair on the unit ball. -/
theorem weighted_extension {c : Choices} (S : Setup c) (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ m η → η ≤ min ellipticThreshold (S.δ_star/2) →
        (∃ D : ReferenceData S, matrixField D.input.g = metric (g := g) (j := j) χ ∧
          matrixField D.input.k = second h χ) ∧
        ∀ D : ReferenceData S,
          EqOn (matrixField D.input.g) (metric (g := g) (j := j) χ) (ball 0 1) →
          EqOn (matrixField D.input.k) (second h χ) (ball 0 1) →
          (ContDiff ℝ ∞ D.g ∧ ContDiff ℝ ∞ D.k ∧
            ∃ hG : IsRiemannian I (metricField D.g), hG.LengthComplete ∧
              Initial.Constraints hG (metricField D.k)) ∧
          (EqOn (matrixField D.g) (metric (g := g) (j := j) χ) (ball 0 1) ∧
            EqOn (matrixField D.k) (second h χ) (ball 0 1)) ∧
          multiNorm ⊤ (m+2) (-1/2) (fun x => D.g x - eSym) + multiNorm ⊤ (m+1) (-3/2) D.k ≤
            ENNReal.ofReal C * (jetSize h χ m + ENNReal.ofReal η) ∧
          weightedNorm ⊤ (m+2) (-1/2) (fun x => D.g x - eSym) +
              weightedNorm ⊤ (m+1) (-3/2) D.k ≤
            ENNReal.ofReal C * (jetSize h χ m + ENNReal.ofReal η) := by
  obtain ⟨C₀,hC₀,hb⟩ := interior_bound.{u₁,u₂,u₃,u₄} m hm
  have hC₁ : 0 < S.Ctame (m+2) := S.tame_pos _ (by omega)
  have hw := weightFactor_one m
  have hw₀ : 0 < weightFactor m := one_pos.trans_le hw
  refine ⟨weightFactor m * (S.Ctame (m+2) * C₀),by positivity,?_⟩
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η Z hη
  refine ⟨⟨coordinateReference S Z (hη.trans (min_le_right _ _)),rfl,rfl⟩,fun D hg hk => ?_⟩
  have hs : size (matrixField D.input.g) (matrixField D.input.k) 1 m = Xsize h χ m 1 :=
    size_congr χ.open_target (Setting.unit_ball Z) (metric_smooth h χ Z.chart)
      (second_smooth h χ Z.chart) hg hk m
  have hi : D.input.D m ≤ ENNReal.ofReal C₀ * (jetSize h χ m + ENNReal.ofReal η) :=
    (input_size D.input m).trans
      (hs.trans_le (le_self_add.trans (hb Z (hη.trans (min_le_left _ _)))))
  have ht : multiNorm ⊤ (m+2) (-1/2) (fun x => D.g x - eSym) + multiNorm ⊤ (m+1) (-3/2) D.k ≤
      ENNReal.ofReal (S.Ctame (m+2) * C₀) * (jetSize h χ m + ENNReal.ofReal η) := by
    refine (D.conclusion.2.2.1 (m+2) (by omega)).trans ?_
    rw [ENNReal.ofReal_mul hC₁.le,mul_assoc]
    exact mul_le_mul_right hi _
  have ha := D.agreement
  refine ⟨⟨D.fields.g_smooth,D.fields.k_smooth,D.metric,D.length_complete,D.constraints⟩,
    ⟨fun x hx => ?_,fun x hx => ?_⟩,?_,?_⟩
  · exact (congrArg (fun z => Extension.Classical.entries z.val)
      (ha.1 (ball_subset_closedBall hx))).trans (hg hx)
  · exact (congrArg (fun z => Extension.Classical.entries z.val)
      (ha.2 (ball_subset_closedBall hx))).trans (hk hx)
  · refine ht.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact le_mul_of_one_le_left (by positivity) hw
  · refine (weight_change m _ _).trans ?_
    rw [ENNReal.ofReal_mul hw₀.le,mul_assoc]
    exact mul_le_mul_right ht _

end Curvature.Terminal.UnitSystem
