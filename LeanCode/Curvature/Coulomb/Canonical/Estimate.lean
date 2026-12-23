import Curvature.Coulomb.Canonical.Norms
import Curvature.Coulomb.Exhaustion

/-!
# The canonical columns on a smooth initial chart

Lemma `st:coulomb:canonical-lemma`. For a coordinate datum with `η ≤ 1/2` the metric is between
`I/2` and `3I/2`, so intrinsic and coordinate norms are comparable. The columns `E = g^{-1/2}`,
their connection and the Ricci tensor are bounded pointwise by `|Dg|` and `|D²g| + |Dg|²`, and
these are at most `C η` in the norms of the statement. The hypotheses (S) and (E) follow from the
comparison with the Euclidean metric.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open Connection.Buffer (Cb H)
open CoordinateDensity (matrix)
open Harmonic (X volumeMeasure ricciSize)
open MetricWeights (Comparable)
open Sobolev (axis classicalGradient Gradient S₃)
open Window (BoundedPath SobolevPath boundedPath_const sobolevPath_const)

local notation "I" => 𝓘(ℝ, X)

/-! ### Memberships of every order -/

/-- The function belongs to `C_b^m` for every `m`. -/
def AllBounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) : Prop :=
  ∀ m, ∃ u : Cb m V, Cb.field u = f

/-- The function belongs to `H^m(dx)` for every `m`. -/
def AllSobolev {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : X → V) : Prop :=
  ∀ m, ∃ u : H m V, H.value m u =ᵐ[volume] f

variable {g : BilinearField I X} {k : Field X ℝ 2}

section Memberships

variable (hg : IsRiemannian I g) (h : ∀ x, matrix g x ∈ band) (hG : AllBounded (matrix g))
    (hD : AllSobolev (classicalGradient (matrix g)))

include h hG in
theorem columns_bounded : AllBounded fun x => frameArray fun j => columns g j x := fun m => by
  obtain ⟨F, -, hF⟩ := (boundedPath_const (k := ⊤) (hG m) 0 0).comp_compact band_compact
    positive_open band_positive rootMap_smooth fun _ _ => h
  exact ⟨F 0, hF 0 ⟨le_rfl, le_rfl⟩⟩

include h hG hD in
theorem value_sobolev {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {L : Mat₃ → Gradient 3 Mat₃ → W} (hL : LinearFamily positive L) :
    AllSobolev (value L (matrix g)) := fun m => by
  obtain ⟨F, -, hF⟩ := hL.path positive_open band_compact band_positive (fun _ _ => h)
    (boundedPath_const (k := ⊤) (hG m) 0 0) (sobolevPath_const (hD m) 0 0)
  exact ⟨F 0, hF 0 ⟨le_rfl, le_rfl⟩⟩

include hg h hG hD in
theorem columns_sobolev :
    AllSobolev (classicalGradient fun x => frameArray fun j => columns g j x) := by
  rw [show (classicalGradient fun x => frameArray fun j => columns g j x) =
    value rootSlope (matrix g) from funext (columns_gradient hg h)]
  exact value_sobolev h hG hD rootSlope_family

include hg h hG hD in
theorem connection_sobolev :
    AllSobolev (slotArray (rotational hg.toSmoothMetric (columns g))) := by
  rw [show slotArray (rotational hg.toSmoothMetric (columns g)) =
    value connectionMap (matrix g) from funext (columns_connection hg h)]
  exact value_sobolev h hG hD connectionMap_family

end Memberships

/-! ### The estimate -/

/-- The factors between the intrinsic and the coordinate norms. -/
def comparisonCost (i : ℕ) : ℝ := √4 ^ i * 4 ^ (3/2:ℝ)

theorem comparisonCost_pos (i : ℕ) : 0 < comparisonCost i := by
  unfold comparisonCost
  positivity

theorem ricci_estimate (hg : IsRiemannian I g) (h : ∀ x, matrix g x ∈ band) :
    ricciSize hg univ ≤ ENNReal.ofReal (4 ^ (3/2:ℝ)) ^ (1/2:ℝ) *
      (ENNReal.ofReal 1080 * eLpNorm (quadratic g) 2 volume) := by
  have hv := (volume_comparison hg (by norm_num : (1:ℝ) ≤ 4) (comparable_of_band h)).1
  rw [ricciSize, Measure.restrict_univ]
  refine (eLpNorm_mono_measure _ hv).trans ?_
  have hn : ENNReal.ofReal ((4:ℝ) ^ (3/2:ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hn, smul_eq_mul,
    show ((1:ℝ≥0∞) / 2).toReal = (1/2:ℝ) by norm_num]
  refine mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2) _
  rw [Real.norm_of_nonneg (r := hg.tensorNorm (Harmonic.ricci hg x)) (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (quadratic_nonneg g x)]
  exact ricci_pointwise hg h x

/-- The estimates of the columns and their connection, with one constant for all metrics. -/
theorem exists_low_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : BilinearField I X) (k : Field X ℝ 2)
    (hg : IsRiemannian I g), eta g k ≤ 1/2 →
      let Γ := rotational hg.toSmoothMetric (columns g)
      IsH1 hg Γ (cov hg.toSmoothMetric Γ) ∧
      ricciSize hg univ + ENNReal.ofReal (normH1 hg Γ (cov hg.toSmoothMetric Γ)) +
          eLpNorm (classicalGradient (matrix g)) 3 volume +
          eLpNorm (classicalGradient fun x => frameArray fun j => columns g j x) 2 volume +
          eLpNorm (classicalGradient fun x => frameArray fun j => columns g j x) 6 volume ≤
        ENNReal.ofReal C * eta g k := by
  obtain ⟨a, ha₀, ha⟩ := value_bounds rootSlope_family positive_open band_compact band_positive
  obtain ⟨b, hb₀, hb⟩ := value_bounds connectionMap_family positive_open band_compact band_positive
  let c₁ : ℝ := (4 ^ (3/2:ℝ)) ^ (1/2:ℝ) * (1080 * (1 + lowCost ^ 2))
  let c₂ : ℝ := comparisonCost 1 * (b * lowCost)
  let c₃ : ℝ := comparisonCost 2 * (90 * b * (1 + lowCost ^ 2))
  let c₄ : ℝ := a * lowCost
  have hl := lowCost_pos
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := mul_nonneg (comparisonCost_pos 1).le (by positivity)
  have h₃ : 0 ≤ c₃ := mul_nonneg (comparisonCost_pos 2).le (by positivity)
  have h₄ : 0 ≤ c₄ := by positivity
  refine ⟨max 1 (c₁ + (c₂ + c₃) + lowCost + c₄ + c₄), le_max_left _ _, fun g k hg hη => ?_⟩
  intro Γ
  have hm (x : X) : matrix g x ∈ band := matrix_band hg ((size_parts (k := k) hg).1.trans hη) x
  have hs : ContDiff ℝ ∞ (matrix g) := matrix_smooth hg
  have hQ : (1:ℝ) ≤ 4 := by norm_num
  have hc : Comparable g 4 := comparable_of_band hm
  have ht : eta g k < ⊤ := hη.trans_lt (by simp)
  obtain ⟨hp, hq⟩ := low_norms hg hη
  have hΓ : Smooth Γ := connection_smooth hg hm
  have hE (p : ℝ≥0∞) (h : p ∈ Icc (2:ℝ≥0∞) 6) :
      eLpNorm (classicalGradient fun x => frameArray fun j => columns g j x) p volume ≤
        ENNReal.ofReal c₄ * eta g k := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := a) (.of_forall fun x => ?_) p).trans
      ((mul_le_mul_right (hp p h) _).trans_eq ?_)
    · rw [columns_gradient hg hm x]
      exact (ha _ hs hm x).1
    · rw [← mul_assoc, ← ENNReal.ofReal_mul ha₀]
  have hR : ricciSize hg univ ≤ ENNReal.ofReal c₁ * eta g k := by
    refine (ricci_estimate hg hm).trans ((mul_le_mul_right (mul_le_mul_right hq _) _).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc (ENNReal.ofReal 1080),
      ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hΓ₀ : eLpNorm (length hg Γ) 2 (volumeMeasure hg) ≤ ENNReal.ofReal c₂ * eta g k := by
    refine (norm_comparison hg hQ hc (by norm_num) Γ).1.trans ?_
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (volume : Measure X)) (f := slotArray Γ)
      (g := classicalGradient (matrix g)) (c := b) (.of_forall fun x => by
        rw [columns_connection hg hm x]
        exact (hb _ hs hm x).1) 2
    refine (mul_le_mul_right (h.trans (mul_le_mul_right (hp 2 ⟨le_rfl, by norm_num⟩) _)) _).trans_eq
      ?_
    change ENNReal.ofReal (comparisonCost 1) * _ = _
    rw [← mul_assoc (ENNReal.ofReal b), ← ENNReal.ofReal_mul hb₀, ← mul_assoc,
      ← ENNReal.ofReal_mul (comparisonCost_pos 1).le]
  have hΓ₁ : eLpNorm (length hg (cov hg.toSmoothMetric Γ)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal c₃ * eta g k := by
    refine (norm_comparison hg hQ hc (by norm_num) (cov hg.toSmoothMetric Γ)).1.trans ?_
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (volume : Measure X))
      (f := slotArray (cov hg.toSmoothMetric Γ)) (g := quadratic g) (c := 90 * b)
      (.of_forall fun x => by
        have hx := covariant_le hg hm hΓ x
        have h₅ : ‖slotArray Γ x‖ ≤ b * ‖classicalGradient (matrix g) x‖ := by
          rw [columns_connection hg hm x]
          exact (hb _ hs hm x).1
        have h₆ : ‖classicalGradient (slotArray Γ) x‖ ≤ b * quadratic g x := by
          rw [show slotArray Γ = value connectionMap (matrix g) from
            funext (columns_connection hg hm)]
          exact (hb _ hs hm x).2
        have h₇ := mul_le_mul_of_nonneg_left h₅ (norm_nonneg (classicalGradient (matrix g) x))
        have h₈ : ‖classicalGradient (matrix g) x‖ ^ 2 ≤ quadratic g x :=
          le_add_of_nonneg_left (norm_nonneg _)
        have h₉ := mul_le_mul_of_nonneg_left h₈ hb₀
        rw [Real.norm_of_nonneg (quadratic_nonneg g x)]
        nlinarith) 2
    refine (mul_le_mul_right (h.trans (mul_le_mul_right hq _)) _).trans_eq ?_
    change ENNReal.ofReal (comparisonCost 2) * _ = _
    rw [← mul_assoc (ENNReal.ofReal (90 * b)), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (comparisonCost_pos 2).le]
  have hf₀ : eLpNorm (length hg Γ) 2 (volumeMeasure hg) < ⊤ :=
    hΓ₀.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht)
  have hf₁ : eLpNorm (length hg (cov hg.toSmoothMetric Γ)) 2 (volumeMeasure hg) < ⊤ :=
    hΓ₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht)
  have hcov : Smooth (cov hg.toSmoothMetric Γ) := hΓ.derivative hg.toSmoothMetric
  refine ⟨⟨?_, ?_, hΓ.weak hg.toSmoothMetric⟩, ?_⟩
  · exact hΓ.mem_of_array hg hQ hc (by norm_num) ((norm_comparison hg hQ hc (by norm_num)
      Γ).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀))
  · exact hcov.mem_of_array hg hQ hc (by norm_num) ((norm_comparison hg hQ hc (by norm_num)
      (cov hg.toSmoothMetric Γ)).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁))
  · have hN : ENNReal.ofReal (normH1 hg Γ (cov hg.toSmoothMetric Γ)) ≤
        ENNReal.ofReal (c₂ + c₃) * eta g k := by
      rw [normH1, size, size, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_add h₂ h₃, add_mul]
      exact add_le_add (ENNReal.ofReal_toReal_le.trans hΓ₀) (ENNReal.ofReal_toReal_le.trans hΓ₁)
    refine (add_le_add (add_le_add (add_le_add (add_le_add hR hN) (hp 3 ⟨by norm_num, by norm_num⟩))
      (hE 2 ⟨le_rfl, by norm_num⟩)) (hE 6 ⟨by norm_num, le_rfl⟩)).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_add h₁ (by positivity),
      ← ENNReal.ofReal_add (by positivity) hl.le, ← ENNReal.ofReal_add (by positivity) h₄,
      ← ENNReal.ofReal_add (by positivity) h₄]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

/-- **Lemma `st:coulomb:canonical-lemma`.** The columns `E = g^{-1/2}` of a coordinate datum with
`η ≤ 1/2` form a smooth orthonormal frame. The columns are in `C_b^m`, and their derivatives and the
connection `Γ_{ab}(X) = g(∇_X E_b, E_a)` are in `H^m(dx)` for all `m`. The low norms are at most
`C_E η` with an absolute constant, and the metric satisfies (S) and (E) with absolute constants. -/
theorem canonical_columns : ∃ C_E C_A : ℝ, 1 ≤ C_E ∧ 1 ≤ C_A ∧
    ∀ (g : BilinearField I X) (k : Field X ℝ 2) (D : Datum g k), eta g k ≤ 1/2 →
      AllBounded (matrix g) → AllBounded (fun x => (matrix g x)⁻¹) →
      AllSobolev (classicalGradient (matrix g)) →
      let E := columns g
      let Γ := rotational D.riemannian.toSmoothMetric E
      ((∀ x, (frameArray fun j => E j x).PosDef ∧
          (frameArray fun j => E j x) ^ 2 = (matrix g x)⁻¹) ∧
        Frame g E ∧ (∀ j, ContDiff ℝ ∞ (E j)) ∧
        AllBounded (fun x => frameArray fun j => E j x) ∧
        AllSobolev (classicalGradient fun x => frameArray fun j => E j x) ∧
        AllSobolev (slotArray Γ)) ∧
      (IsH1 D.riemannian Γ (cov D.riemannian.toSmoothMetric Γ) ∧
        ricciSize D.riemannian univ +
            ENNReal.ofReal (normH1 D.riemannian Γ (cov D.riemannian.toSmoothMetric Γ)) +
            eLpNorm (classicalGradient (matrix g)) 3 volume +
            eLpNorm (classicalGradient fun x => frameArray fun j => E j x) 2 volume +
            eLpNorm (classicalGradient fun x => frameArray fun j => E j x) 6 volume ≤
          ENNReal.ofReal C_E * eta g k) ∧
      IsSlice D.riemannian ∧ IsSobolev D.riemannian (4 / √3 * 4 ^ (3/2:ℝ)) ∧
        IsExhausted D.riemannian C_A := by
  obtain ⟨C, hC, hb⟩ := exists_low_bound
  obtain ⟨hs, hc, hr, -, h₁, -⟩ := Weighted.unit_cutoff
  let χ : X → ℝ := Weighted.θ
  let C_A : ℝ := max 1 (max ((4:ℝ) ^ (1/2:ℝ) * (eLpNorm (classicalGradient χ) ⊤ volume).toReal)
    (4 * (eLpNorm (classicalGradient χ) 3 volume).toReal))
  refine ⟨C, C_A, hC, le_max_left _ _, fun g k D hη hG _ hD => ?_⟩
  intro E Γ
  have hg := D.riemannian
  have hm (x : X) : matrix g x ∈ band := matrix_band hg ((size_parts (k := k) hg).1.trans hη) x
  obtain ⟨hS, hK, -, -, hA⟩ := exhaustion hg (by norm_num : (1:ℝ) ≤ 4) (comparable_of_band hm)
    (χ := χ) hs hc hr fun x hx => h₁ x (mem_ball_zero_iff.mp hx).le
  exact ⟨⟨columns_root hg hm, columns_frame hg hm, columns_smooth hg hm, columns_bounded hm hG,
    columns_sobolev hg hm hG hD, connection_sobolev hg hm hG hD⟩, hb g k hg hη, hS, hK,
    hA C_A le_rfl⟩

end Curvature.Coulomb.Canonical
