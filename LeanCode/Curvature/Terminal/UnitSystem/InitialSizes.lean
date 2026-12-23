import Curvature.Terminal.PreparedDatum.Low
import Curvature.Terminal.UnitSystem.ScaledPair
import Curvature.Terminal.UnitSystem.SizeProducts

/-!
# Intrinsic sizes on a preserved harmonic ball

Lemma `st:fd190-3:initial`. For the scaled extension `z♯` of a terminal
datum put `𝔇₀ = η` and `𝔇_j = η + P_j(ℝ³,z♯)`. The low coordinate size of
`z♯` is at most `2η ≤ 2`, so the intrinsic budget has constants which
depend on the order alone. The extension bound gives `𝔇_p ≤ B_p (H_p+η)`.
The balance lemma and `η + P₀ ≤ K η` give the product bound for lists of
any length, with any number of zero indices.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum)
open Extension.Classical (Choices Setup ReferenceData matrixField)
open Extension.DatumNorms (extensionSize referenceSize datumSize datum_norms)
open Registration (Sharp.metric Sharp.second Sharp.Valid)
open Sequence.InitialHierarchy (D_intrinsic)
local notation "I" => 𝓘(ℝ,X)
universe u₁ u₂ u₃ u₄

section Sizes

variable (V : MaximalData) (η : ℝ)

/-- The sizes `𝔇_j` of a maximal vacuum datum. Index zero is exactly `η`. -/
def initialSize (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ENNReal.ofReal η else ENNReal.ofReal η + V.P j

theorem initialSize_zero : initialSize V η 0 = ENNReal.ofReal η := rfl

theorem initialSize_pos {j : ℕ} (hj : 1 ≤ j) :
    initialSize V η j = ENNReal.ofReal η + V.P j := if_neg (by omega)

theorem initialSize_le (j : ℕ) : initialSize V η j ≤ ENNReal.ofReal η + V.P j := by
  unfold initialSize
  split
  · exact le_self_add
  · exact le_rfl

theorem initialSize_mono : Monotone (initialSize V η) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [initialSize_zero]
    unfold initialSize
    split
    · exact le_rfl
    · exact le_self_add
  · rw [initialSize_pos V η hi,initialSize_pos V η (hi.trans_le hij)]
    exact add_le_add le_rfl (V.P_mono hij)

end Sizes

/-- The constant of the intrinsic budget for low coordinate size two. -/
def budgetConstant (m : ℕ) : ℝ := (budget m one_le_two).choose

theorem one_le_budget (m : ℕ) : 1 ≤ budgetConstant m := (budget m one_le_two).choose_spec.1

variable {c : Choices} {S : Setup c} {D : ReferenceData S} {η : ℝ}

/-- The scaled pair has low coordinate size at most `2η`. -/
theorem scaled_low (hη : 0 ≤ η)
    (hd : datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (η/2)) :
    Budget.coordinateSize (Sharp.metric D) (Sharp.second D) 0 ≤ ENNReal.ofReal (2*η) := by
  obtain ⟨hg,hk⟩ := joined_smooth D
  have h₁ := (datum_norms hg hk 0).1.trans (mul_le_mul_right hd _)
  have h₂ := (scaled_size D 0).trans (mul_le_mul_right h₁ _)
  have h₄ : (4:ℝ) ^ (((0:ℕ):ℝ)+1/2) = 2 := by
    rw [Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow]
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h₅ : √2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  rw [h₄,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul zero_le_two] at h₂
  exact h₂.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- The intrinsic budget for the scaled pair at every order. -/
theorem scaled_budget (V : Sharp.Valid D false)
    (h₀ : Budget.coordinateSize (Sharp.metric D) (Sharp.second D) 0 ≤ ENNReal.ofReal 2) (m : ℕ) :
    V.datum.P m ≤ ENNReal.ofReal (budgetConstant m) *
        Budget.coordinateSize (Sharp.metric D) (Sharp.second D) m ∧ V.datum.P m < ⊤ := by
  have hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (Sharp.second D)) univ :=
    V.datum.k_regular
  have hf : Budget.coordinateSize (Sharp.metric D) (Sharp.second D) m < ⊤ :=
    (scaled_size D m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (datum_finite D m))
  have h := (budget m one_le_two).choose_spec.2 V.riemannian hk (scaled_comparable D) h₀ hf
  have he : V.datum.P m = V.riemannian.intrinsicSize hk.coarea m :=
    (size_borel V.riemannian hk.coarea m).symm
  rw [he]
  exact ⟨h.1,h.1.trans_lt h.2⟩

/-- The factor in `η + P₀ ≤ K η`. -/
def lowFactor : ℝ := 1 + 2 * budgetConstant 0

theorem one_le_lowFactor : 1 ≤ lowFactor := by
  have := one_le_budget 0
  unfold lowFactor
  linarith

theorem lowest_size (V : Sharp.Valid D false) (hη₀ : 0 < η) (hη : η ≤ 1)
    (hd : datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (η/2)) :
    ENNReal.ofReal η + V.datum.P 0 ≤ ENNReal.ofReal (lowFactor * η) := by
  have hl := scaled_low hη₀.le hd
  have hC := one_le_budget 0
  have hb := (scaled_budget V (hl.trans (ENNReal.ofReal_le_ofReal (by linarith))) 0).1.trans
    (mul_le_mul_right hl _)
  rw [← ENNReal.ofReal_mul (by linarith)] at hb
  refine (add_le_add le_rfl hb).trans_eq ?_
  rw [← ENNReal.ofReal_add hη₀.le (by positivity)]
  congr 1
  unfold lowFactor
  ring

/-- The balance lemma for the scaled pair, with powers of the exact lowest size `η`. -/
theorem size_interpolation (V : Sharp.Valid D false) (hη₀ : 0 < η) (hη : η ≤ 1)
    (hd : datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (η/2))
    {p n r : ℕ} (hnp : n ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n) (hr : 1 ≤ r) :
    (initialSize V.datum η r).toReal ≤ Recovery.Balance.constant p * lowFactor *
      η ^ (1-(r:ℝ)/n) * (initialSize V.datum η n).toReal ^ ((r:ℝ)/n) := by
  have hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (Sharp.second D)) univ :=
    V.datum.k_regular
  have he (i : ℕ) : Sequence.InitialHierarchy.D V.riemannian hk η i =
      ENNReal.ofReal η + V.datum.P i := by
    rw [D_intrinsic]
    exact congrArg (ENNReal.ofReal η + ·) (size_borel V.riemannian hk.coarea i)
  have h₂ := (scaled_low hη₀.le hd).trans (ENNReal.ofReal_le_ofReal (by linarith : 2*η ≤ 2))
  have hf (i : ℕ) : ENNReal.ofReal η + V.datum.P i < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,(scaled_budget V h₂ i).2⟩
  have hb := ((Recovery.Balance.balance V.riemannian hk one_le_two (scaled_comparable D)
    hη₀).2.2 n hn (by rw [he]; exact hf n) (Recovery.Balance.constant p) (balance_mono hnp)).1 r hrn
  rw [he,he,he] at hb
  rw [initialSize_pos _ _ hr,initialSize_pos _ _ hn]
  have hc := one_le_balance p
  have hK := one_le_lowFactor
  have hK₀ : 0 ≤ lowFactor := zero_le_one.trans hK
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 0 ≤ 1-(r:ℝ)/n := sub_nonneg.mpr ((div_le_one hn₀).mpr (Nat.cast_le.mpr hrn))
  have ht₁ : 1-(r:ℝ)/n ≤ 1 := by
    have : 0 ≤ (r:ℝ)/n := by positivity
    linarith
  have h₀ : (ENNReal.ofReal η + V.datum.P 0).toReal ^ (1-(r:ℝ)/n) ≤
      lowFactor * η ^ (1-(r:ℝ)/n) := by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lowest_size V hη₀ hη hd)
    rw [ENNReal.toReal_ofReal (by positivity)] at hl
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hl ht).trans ?_
    rw [Real.mul_rpow hK₀ hη₀.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hη₀.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hK ht₁).trans_eq (Real.rpow_one _)
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hc)

/-- Lemma `st:fd190-3:initial`. The constants depend on the extension
choices and the order only. The scaled pair enters through its maximal
vacuum record `V`. Its comparison with `e/2` and `2e` always holds. -/
theorem initial_sizes {c : Choices} (S : Setup c) (p : ℕ) (hp : 1 ≤ p) :
    ∃ B L : ℝ, 1 ≤ B ∧ 1 ≤ L ∧
    ∀ {F : Type u₁} {K : Type u₂} {M : Type u₃} {N : Type u₄}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
      [IsManifold I ∞ M] [IsManifold J ∞ N]
      {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
      {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
      {χ : OpenPartialHomeomorph M X}
      [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {η : ℝ},
      Setting h χ p η → η ≤ min 1 (min ellipticThreshold (S.δ_star/2)) →
      ∀ D : ReferenceData S,
        EqOn (matrixField D.input.g) (metric (g := g) (j := j) χ) (ball 0 1) →
        EqOn (matrixField D.input.k) (second h χ) (ball 0 1) →
        datumSize extensionSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (η/2) →
        ∀ V : Sharp.Valid D false,
          (∀ i ≤ p, initialSize V.datum η i < ⊤) ∧ Monotone (initialSize V.datum η) ∧
          initialSize V.datum η p ≤ ENNReal.ofReal B * (jetSize h χ p + ENNReal.ofReal η) ∧
          ProductBound (initialSize V.datum η) L η p := by
  obtain ⟨C,hC,hb⟩ := weighted_extension.{u₁,u₂,u₃,u₄} S p hp
  have hP := one_le_budget p
  have hP₀ : 0 < budgetConstant p := one_pos.trans_le hP
  have h4 : (0:ℝ) < 4 ^ ((p:ℝ)+1/2) := by positivity
  have hQ : 1 ≤ Recovery.Balance.constant p * lowFactor :=
    one_le_mul_of_one_le_of_one_le (one_le_balance p) one_le_lowFactor
  refine ⟨1 + budgetConstant p * (4 ^ ((p:ℝ)+1/2) * C),
    (Recovery.Balance.constant p * lowFactor) ^ p,le_add_of_nonneg_right (by positivity),
    one_le_pow₀ hQ,?_⟩
  intro F K M N _ _ _ _ _ _ _ _ J _ _ g j T o h χ _ _ _ η Z hη D hg hk hd V
  have hη₀ := Z.positive
  have hη₁ : η ≤ 1 := hη.trans (min_le_left _ _)
  have h₂ := (scaled_low hη₀.le hd).trans (ENNReal.ofReal_le_ofReal (by linarith : 2*η ≤ 2))
  have hf (i : ℕ) : initialSize V.datum η i < ⊤ := (initialSize_le _ _ i).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,(scaled_budget V h₂ i).2⟩)
  refine ⟨fun i _ => hf i,initialSize_mono _ _,?_,
    product_sizes hη₀ hQ rfl (initialSize_mono _ _) (fun i _ => hf i)
      fun n hn hn₁ r hr hr₁ => size_interpolation V hη₀ hη₁ hd hn hn₁ hr hr₁⟩
  have he : datumSize referenceSize (matrixField D.g) (matrixField D.k) p ≤
      ENNReal.ofReal C * (jetSize h χ p + ENNReal.ofReal η) := by
    rw [(datum_sizes D p).2]
    exact ((hb Z (hη.trans (min_le_right _ _))).2 D hg hk).2.2.2
  have hs := (scaled_budget V h₂ p).1.trans (mul_le_mul_right
    ((scaled_size D p).trans (mul_le_mul_right he _)) _)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_assoc] at hs
  rw [initialSize_pos _ _ hp,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    add_mul,one_mul]
  exact add_le_add le_add_self hs

end Curvature.Terminal.UnitSystem
